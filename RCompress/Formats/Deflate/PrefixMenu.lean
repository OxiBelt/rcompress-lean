import RCompress.Formats.Deflate.PrefixRefresh
import RCompress.Formats.Deflate.DetachWire

namespace RCompress.Deflate.Refresh
open LZ

/-- A prefix is materialized just once for a menu of independent parsers. -/
def variants (choices : List Training.Source) (v : Bind.View) :=
  (stage v.history v.tokens).toList.flatMap fun p =>
    choices.map fun parser => Detach.emit (replace parser p)

def pick (choices : List Training.Source) (v : Bind.View) :=
  (Detach.chooseRaw v :: variants choices v).minOn List.length (by simp)

variable {supplied : Option Bytes} {k n : Nat} {s : Bind.View} {bs x : Bytes}

theorem eligible (ok : Bind.Source supplied k bs s x) (choices : List Training.Source)
    {body : Bytes} (mem : body ∈ variants choices s) : Stream .complete 32768 [] x body := by
  rw [variants,portion ok.widen] at mem
  simp only [Option.toList_some,List.flatMap_singleton,List.mem_map] at mem
  obtain ⟨parser,_,rfl⟩ := mem
  exact (Detach.emit_ok (Credit.splice ok.widen (Nat.le_refl _) (parser.valid ..))).1

theorem picked (ok : Bind.Source supplied k bs s x) (choices : List Training.Source) :
    Stream .complete 32768 [] x (pick choices s) ∧
    (pick choices s).length ≤ (Detach.chooseRaw s).length ∧
    ∀ z ∈ variants choices s, (pick choices s).length ≤ z.length := by
  let xs := Detach.chooseRaw s :: variants choices s
  have mem : pick choices s ∈ xs := List.minOn_mem
  exact ⟨(List.mem_cons.mp mem).elim (fun eq => eq.symm ▸ Detach.rawValid ok) (eligible ok choices),
    List.apply_minOn_le_of_mem List.mem_cons_self,
    fun _ m => List.apply_minOn_le_of_mem (List.mem_cons_of_mem _ m)⟩

def gzip (choices : List Training.Source) (supplied : Option Bytes) (refill k : Nat) (bs : Bytes) :=
  (Bind.read supplied refill k bs).map fun s => Repack.gFrame s.info (pick choices s)

theorem delivered {choices : List Training.Source} {refill : Nat} {wire : Bytes}
    (hit : gzip choices supplied refill k bs = some wire) :
    ∃ xs base, Zlib.decode supplied k bs = some xs ∧ Gzip.decode k wire = some xs ∧
      Detach.gzip supplied refill k bs = some base ∧ wire.length ≤ base.length := by
  obtain ⟨v,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨xs,ok⟩ := Bind.read_iff.mp found
  have z := picked ok choices
  refine ⟨xs,Repack.gFrame v.info (Detach.chooseRaw v),Zlib.decode_iff.mpr
    ⟨ok.length,ok.original⟩,?_,by rw [Detach.gzip,found];rfl,?_⟩
  · rw [ok.values]
    exact Gzip.decode_iff.mpr ⟨ok.length,(Repack.gValid z.1).file⟩
  · rw [Repack.gCost,Repack.gCost]
    exact Nat.add_le_add_right z.2.1 _

theorem admission {choices : List Training.Source} {refill : Nat} :
    (∃ target, gzip choices supplied refill k bs = some target) ↔
    ∃ xs, Zlib.decode supplied k bs = some xs := by
  rw [← Bind.available (refill := refill)]
  cases e : Bind.read supplied refill k bs <;> simp [gzip,e]

end RCompress.Deflate.Refresh
