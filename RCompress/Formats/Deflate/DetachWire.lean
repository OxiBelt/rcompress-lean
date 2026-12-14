import RCompress.Formats.Deflate.BindOptions
import RCompress.Formats.Deflate.DetachWalk
import RCompress.Formats.Deflate.TrainedWriter
import RCompress.Formats.Deflate.Wrapped

namespace RCompress.Deflate.Detach
open LZ

/-- The plain stored alternative would require the expanded output.
    Compare the trained and fixed forms of the same repaired parse. -/
def emit (ts : List Token) :=
  let dyn := Training.raw ts
  if dyn.length < Packed.bytesFor ts then dyn else Packed.block 64 ts

theorem emit_ok {xs : Bytes} {ts : List Token} (valid : Expands limits [] ts xs) :
    Stream .complete 32768 [] xs (emit ts) ∧
    (emit ts).length = min (Training.raw ts).length (Packed.block 64 ts).length := by
  have exact : (Packed.block 64 ts).length = Packed.bytesFor ts := Packed.size _ (fixed_ready valid)
  rw [emit,← exact]
  split
  · exact ⟨Training.stream valid,by omega⟩
  · exact ⟨Packed.wire _ valid _,by omega⟩

def fresh (v : Bind.View) := detached v.history.toArray v.tokens

def chooseRaw (v : Bind.View) :=
  if (Credit.bill v.tokens).seed = 0 then v.raw else emit (fresh v)

def gzip (supplied : Option Bytes) (refill k : Nat) (bs : Bytes) :=
  (Bind.read supplied refill k bs).map fun s => Repack.gFrame s.info (chooseRaw s)

variable {supplied : Option Bytes} {k refill : Nat} {s : Bind.View} {bs xs target : Bytes}

theorem noHistory (ok : Bind.Source supplied k bs s xs) :
    Expands limits [] (fresh s) xs :=
  preserves (by simpa using ok.widen)

theorem rawValid (ok : Bind.Source supplied k bs s xs) :
    Stream .complete 32768 [] xs (chooseRaw s) := by
  rw [chooseRaw];split
  next free => exact (Context.detach ok.parsed ok.grammar).mpr free
  next => exact (emit_ok (noHistory ok)).1

theorem decoded (hit : gzip supplied refill k bs = some target) :
    ∃ xs, Zlib.decode supplied k bs = some xs ∧ Gzip.decode k target = some xs := by
  obtain ⟨s,read,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨xs,ok⟩ := Bind.read_iff.mp read
  rw [ok.values]
  exact ⟨xs,Zlib.decode_iff.mpr ⟨ok.length,ok.original⟩,Gzip.decode_iff.mpr
    ⟨ok.length,(Repack.gValid (rawValid ok)).file⟩⟩

theorem admission :
    (∃ target, gzip supplied refill k bs = some target) ↔
    ∃ xs, Zlib.decode supplied k bs = some xs := by
  rw [← Bind.available (refill := refill)]
  cases e : Bind.read supplied refill k bs <;> simp [gzip,e]

end RCompress.Deflate.Detach
