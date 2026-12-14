import RCompress.Formats.Deflate.AliasInflate
import RCompress.Formats.Deflate.AliasChoice

namespace RCompress.Deflate.Variant
open Wire LZ RCompress.Deflate.Dynamic

def shortest (b : Books) : List Token → Bits
  | [] => pick b none
  | t::ts => pick b (some t) ++ shortest b ts

variable {b : Books} {ts : List Token} {bs : Bits} {h out : Bytes} {w k : Nat}

theorem optimal (ok : Events b.ll b.dd ts bs) :
    Events b.ll b.dd ts (shortest b ts) ∧ (shortest b ts).length ≤ bs.length := by
  induction ok with
  | endCode stop =>
    obtain ⟨hit,length⟩ := best stop
    exact ⟨.endCode hit,length⟩
  | next one _ ih =>
    obtain ⟨hit,length⟩ := best one
    rw [shortest,List.length_append,List.length_append]
    exact ⟨.next hit ih.1,Nat.add_le_add length ih.2⟩

theorem roundtrip (ok : Events b.ll b.dd ts bs) (exec : Expands (Fused.policy w) h ts out)
    (credit : out.length ≤ k) (tail : Bits) :
    expand b.ll b.dd w h k (shortest b ts++tail) = some (out,tail) :=
  payload_iff.mpr ⟨credit,_,⟨_,(optimal ok).1,exec⟩,rfl⟩

theorem remap (ok : Payload b.ll b.dd w h out bs) :
    ∃ ts, Events b.ll b.dd ts bs ∧
      Payload b.ll b.dd w h out (shortest b ts) ∧ (shortest b ts).length ≤ bs.length := by
  obtain ⟨ts,trace,result⟩ := ok
  exact ⟨_,trace,⟨_,(optimal trace).1,result⟩,(optimal trace).2⟩

end RCompress.Deflate.Variant
