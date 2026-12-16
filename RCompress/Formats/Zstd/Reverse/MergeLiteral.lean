import RCompress.Cost.ZstdDominance

namespace RCompress.Zstd.Backward.Fuse
open RCompress.Zstd.Quotient RCompress.Zstd.Seq FSE RCompress.Wire

/-- Compare two transitions to one, retaining enough credit to
    absorb any earlier entropy context. -/
def Saves (book : Book) (s i j k : Nat) (last : Bool)
    (before after floor : Nat) :=
  let a := atCell book s j
  let b := atCell book a.1 i
  let c := atCell book s k
  after + (if last then 0 else c.2) + penalty c.1 b.1 + floor ≤
    before + b.2 + (if last then 0 else a.2)

instance (book : Book) (s i j k : Nat) (last : Bool) (x y z : Nat) :
    Decidable (Saves book s i j k last x y z) := by unfold Saves;dsimp only;infer_instance

def literalCheck (s i : Nat) :=
  decide (Saves ll s i 0 i false 0 0 3 ∧ (s = 0 → Saves ll s i 0 i true 0 0 4))

theorem literalTable :
    (List.range 4).all (fun s => (List.range litBands.length).all (literalCheck s)) := by
  decide +kernel

theorem literal {s l : Nat} {last : Bool} (state : s < 4)
    (zero : last → s = 0) (valid : l ≤ 131071) :
    let i := Band.find l litBands
    Saves ll s i (Band.find 0 litBands) i last 0 0 (if last then 4 else 3) := by
  have key := Band.find_lt lit_valid (Nat.zero_le l) (by omega)
  have test := List.all_eq_true.mp literalTable s (List.mem_range.mpr state)
  have ⟨a,b⟩ := of_decide_eq_true (List.all_eq_true.mp test _ (List.mem_range.mpr key))
  cases last
  · exact a
  · exact b (zero rfl)

theorem attained :
    ¬Saves ll 1 1 0 1 false 0 0 4 ∧ ¬Saves ll 0 0 0 0 true 0 0 5 := by decide +kernel

end RCompress.Zstd.Backward.Fuse
