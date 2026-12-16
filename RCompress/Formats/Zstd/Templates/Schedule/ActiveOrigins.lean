import RCompress.Formats.Zstd.Templates.Schedule.ScheduleOracle

namespace RCompress.Zstd.Templates.Schedule
open Huffman

def upper (xs : Bytes) := xs.foldl (fun n x => min n x.toNat) 240

theorem high (xs : Bytes) (v : Nat) :
    v ≤ upper xs ↔ v ≤ 240 ∧ ∀ x ∈ xs, v ≤ x.toNat := by
  suffices ∀ start : Nat, v ≤ xs.foldl (fun n x => min n x.toNat) start ↔
      v ≤ start ∧ ∀ x ∈ xs, v ≤ x.toNat from this 240
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro start
    rw [List.foldl_cons,ih,List.forall_mem_cons,← and_assoc]
    exact and_congr (by omega) Iff.rfl

theorem top (xs : Bytes) : upper xs ≤ 240 :=
  ((high xs _).mp (Nat.le_refl _)).1

def span (xs : Bytes) := upper xs+1-(Reduction.earliest xs).val
def asOrigin (n : Nat) : Origin := ⟨n%241,Nat.mod_lt _ (by decide)⟩
def origins (xs : Bytes) : List Origin :=
  (List.range' (Reduction.earliest xs).val (span xs)).map asOrigin

theorem interval (a : Origin) (xs : Bytes) :
    Pairs.Valid a xs ↔ (Reduction.earliest xs).val ≤ a.val ∧ a.val ≤ upper xs := by
  constructor
  · exact fun ok => ⟨(Reduction.below ok).1,(high xs _).mpr ⟨by omega,fun x h => (ok x h).1⟩⟩
  · rintro ⟨lo,hi⟩ x hit
    have bound := (Reduction.extrema xs 0 a.val).mp lo
    exact ⟨((high _ _).mp hi).2 x hit,bound.2 x hit⟩

theorem inRange {a : Origin} {xs : Bytes} :
    a ∈ origins xs ↔ Pairs.Valid a xs := by
  rw [origins,List.mem_map,interval]
  have := top xs
  constructor
  · rintro ⟨n,mem,rfl⟩
    simp only [List.mem_range'_1,span] at mem
    simp only [asOrigin,Nat.mod_eq_of_lt (by omega : n < 241)]
    omega
  · intro h
    exact ⟨a.val,by simp only [List.mem_range'_1,span];omega,
      Fin.ext (Nat.mod_eq_of_lt a.isLt)⟩

theorem narrow {xs : Bytes} (live : xs ≠ []) : (origins xs).length ≤ 16 := by
  obtain ⟨x,h⟩ := List.exists_mem_of_ne_nil xs live
  have lower := ((Reduction.extrema xs 0 _).mp (Nat.le_refl _)).2 x h
  have high := ((high xs _).mp (Nat.le_refl _)).2 x h
  rw [origins,List.length_map,List.length_range']
  unfold span Reduction.earliest
  omega

end RCompress.Zstd.Templates.Schedule
