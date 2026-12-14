import RCompress.Formats.Deflate.AliasReady
import RCompress.Formats.Deflate.Trained
import RCompress.Algorithms.Credit.SpanValid

namespace RCompress.Deflate.Variant.Learn
open LZ Wire RCompress.Deflate.Dynamic

/-- Used to train prices only. Never use the resulting tokens for replay. -/
def mapToken (use284 : Bool) : Token → Token
  | .copy d n => .copy d (if use284 ∧ n = 258 then 257 else n)
  | .lit a => .lit a

def sample (use284 : Bool) (ts : List Token) := ts.map (mapToken use284)

theorem identity (ts : List Token) : sample false ts = ts := by
  have eq : mapToken false = id := by funext t;cases t <;> simp [mapToken]
  simp [sample,eq]

variable {ts : List Token} {b : Books} {use284 : Bool}

theorem fit (valid : Ready fixedLL fixedD ts) (use284 : Bool) :
    Ready fixedLL fixedD (sample use284 ts) := by
  refine ⟨valid.1,?_⟩
  intro u mem
  obtain ⟨t,original,rfl⟩ := List.mem_map.mp mem
  have ok := valid.2 _ original
  cases t with
  | lit a => exact ok
  | copy d n =>
    rw [mapToken]
    split
    · exact Repair.fixed_copy (by decide) (by decide) ok.2.2.1 ok.2.2.2.1
    · exact ok

theorem witness (valid : Ready fixedLL fixedD ts) (h : Bytes) (enough : 32768 ≤ h.length) :
    ∃ x, Expands limits h ts x := by
  induction ts generalizing h with
  | nil => exact ⟨_,.nil _⟩
  | cons t ts ih =>
    obtain ⟨one,rest⟩ := ready_cons.mp valid
    have existsStep : ∃ x, Step limits h t x := by
      cases t with
      | lit b => exact ⟨[b],rfl⟩
      | copy d n =>
        exact Credit.legal.mpr ⟨⟨one.2.2.1,Nat.lt_of_lt_of_le (by decide) one.1,
          one.1,one.2.1⟩,Nat.le_trans one.2.2.2.1 enough,one.2.2.2.1⟩
    obtain ⟨ys,step⟩ := existsStep
    obtain ⟨zs,more⟩ := ih rest (h++ys) (by rw [List.length_append];omega)
    exact ⟨_,.cons step more⟩

theorem trained (valid : Ready fixedLL fixedD ts) :
    Ready (Training.train ts).ll (Training.train ts).dd ts := by
  obtain ⟨_,path⟩ := witness valid (List.replicate 32768 0) (by rw [List.length_replicate];exact Nat.le_refl _)
  exact Training.trained path

theorem price (valid : Ready fixedLL fixedD ts) (live : Ready b.ll b.dd ts) :
    (body (Training.train ts).ll (Training.train ts).dd ts).length ≤
      (body b.ll b.dd ts).length := by
  obtain ⟨_,path⟩ := witness valid (List.replicate 32768 0) (by rw [List.length_replicate];exact Nat.le_refl _)
  exact Training.minimum path b live

end RCompress.Deflate.Variant.Learn
