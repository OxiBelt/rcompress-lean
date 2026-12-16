import RCompress.Formats.Brotli.Scalars.WordPartition

namespace RCompress.Brotli.Scalars

theorem chop {p : Bytes} {ps : List Bytes} (head : p ≠ [])
    (lim : p.length ≤ width p) (tail : p.length < width p → ps = []) :
    groups (p++ps.flatten) = p :: groups ps.flatten := by
  have ne : p++ps.flatten ≠ [] := by simp [head]
  have eq : width (p++ps.flatten) = width p := by
    cases p with
    | nil => contradiction
    | cons => rfl
  rw [groups,ite_eq_right ne,eq]
  by_cases full : p.length = width p
  · rw [← full,List.take_left,List.drop_left]
  have only := tail (by omega)
  subst ps
  simp only [List.flatten_nil,List.append_nil,List.take_of_length_le lim,List.drop_eq_nil_of_le lim]

theorem canonical {ps : List Bytes} (h : Partition ps) : groups ps.flatten = ps := by
  induction h with
  | nil => rw [List.flatten_nil,groups,ite_eq_left rfl]
  | cons head lim tail _ ih => rw [List.flatten_cons,chop head lim tail,ih]

def act (all : Bool) (n : Nat) : List Bytes → List Bytes
  | [] => []
  | p::ps => move n p :: (if all then ps.map (move n) else ps)

def applyShift (all : Bool) (n : Nat) (xs : Bytes) := (act all n (groups xs)).flatten

theorem mapPartition {ps : List Bytes} (h : Partition ps) (n : Nat) :
    Partition (ps.map (move n)) := by
  induction h with
  | nil => exact .nil
  | @cons p ps ne le term _ ih =>
    rw [List.map_cons]
    have sz := extent n p
    have same : width (move n p) = width p := stable n p
    exact .cons (List.ne_nil_of_length_pos (by rw [sz];exact List.length_pos_iff.mpr ne))
      (by omega) (fun less => by rw [term (by omega),List.map_nil]) ih

theorem stays {ps : List Bytes} (h : Partition ps) (all : Bool) (n : Nat) :
    Partition (act all n ps) := by
  cases all with
  | true =>
    have ok := mapPartition h n
    cases ps <;> exact ok
  | false =>
    cases h with
    | nil => exact .nil
    | @cons p ps ne le term tail =>
      have same : width (move n p) = width p := stable n p
      have sz := extent n p
      exact .cons (List.ne_nil_of_length_pos (by rw [sz];exact List.length_pos_iff.mpr ne))
        (by omega) (fun less => term (by omega)) tail

theorem repartition (all : Bool) (n : Nat) (xs : Bytes) :
    groups (applyShift all n xs) = act all n (groups xs) :=
  canonical (stays (splitCorrect xs).1 all n)

end RCompress.Brotli.Scalars
