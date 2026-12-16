import RCompress.Formats.Zstd.Reverse.ChoiceFrames
import RCompress.Formats.Zstd.Joint.FrameVectors

namespace RCompress.Zstd.Backward.Search.Wire

abbrev Batch := List (Zstd.Joined.Request × Action)

def wires (xs : Batch) := xs.flatMap fun x => frame x.1 x.2

def sources (xs : Batch) := xs.flatMap fun x => x.1.source

def Certified (s : Solver) (xs : Batch) := ∀ x ∈ xs,
  0 < x.1.width ∧ x.1.source.length ≤ 131072 ∧ x.2 ∈ options s (fresh x.1)

variable {s : Solver} {xs : Batch}

theorem series (ok : Certified s xs) (nonempty : xs ≠ []) (rule : WindowRule) :
    Stream (Group.profile rule) (wires xs) (sources xs) := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    have ⟨wide,small,hit⟩ := ok x List.mem_cons_self
    have head := sound_frame wide small hit rule
    rw [wires,sources,List.flatMap_cons,List.flatMap_cons]
    by_cases empty : xs = []
    · subst xs;simpa using head
    · exact Zstd.Joined.Stored.Wire.append_stream head (ih (fun y hy => ok y (List.mem_cons_of_mem _ hy)) empty)

theorem combined {k : Nat} (ok : Certified s xs) (nonempty : xs ≠ [])
    (rule : WindowRule) (room : (sources xs).length ≤ k) :
    Zstd.decode (Group.profile rule) k (wires xs) = some (sources xs) :=
  (Zstd.decode_iff _ ..).mpr ⟨series ok nonempty rule,room⟩

theorem bounded (ok : Certified s xs) :
    (wires xs).length ≤ (sources xs).length+9*xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have ⟨wide,small,hit⟩ := ok x List.mem_cons_self
    have high := (envelope wide small hit).2.1
    have later := ih (fun y hy => ok y (List.mem_cons_of_mem _ hy))
    rw [wires,sources,List.flatMap_cons,List.flatMap_cons,
      List.length_append,List.length_append,List.length_cons,Nat.mul_succ]
    unfold wires sources at later
    omega

end RCompress.Zstd.Backward.Search.Wire
