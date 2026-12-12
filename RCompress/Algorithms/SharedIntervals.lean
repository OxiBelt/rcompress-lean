import RCompress.Formats.Shared.Compile

namespace RCompress.Shared.Routing
open Brotli

def mass (n : Nat) : List Dictionary → Nat
  | [] => 0
  | d::ds => d.capacity n + mass n ds

variable {n id i base : Nat} {a b ds : List Dictionary} {d : Dictionary}

theorem mass_append (n : Nat) (a b : List Dictionary) :
    mass n (a ++ b) = mass n a + mass n b := by
  induction a <;> simp [mass, *,Nat.add_assoc]

theorem limit (n : Nat) (valid : ∀ dict ∈ ds, wellFormed dict) :
    mass n ds ≤ ds.length * 8355840 := by
  induction ds with
  | nil => simp [mass]
  | cons d ds ih =>
    obtain ⟨ok,tail⟩ := List.forall_mem_cons.mp valid
    have bound := capacity_bound ok n
    have := ih tail
    rw [mass,List.length_cons,Nat.succ_mul]
    omega

theorem lookup_append (n : Nat) (a b : List Dictionary) (id : Nat) :
    lookup n (a ++ b) id = if id < mass n a then lookup n a id
      else lookup n b (id - mass n a) := by
  induction a generalizing id with
  | nil => simp [mass]
  | cons d ds ih =>
    rw [List.cons_append,lookup,lookup,mass,ih]
    by_cases small : id < d.capacity n
    · simp [small,show id < d.capacity n + mass n ds by omega]
    · simp only [small,↓reduceIte,Nat.sub_sub]
      by_cases front : id < d.capacity n + mass n ds
      · rw [ite_eq_left front,ite_eq_left (by omega : id-d.capacity n < mass n ds)]
      · rw [ite_eq_right front,ite_eq_right (by omega : ¬id-d.capacity n < mass n ds)]

theorem singleton (d : Dictionary) (n id : Nat) : lookup n [d] id = d.get n id := by
  rw [lookup]
  split
  · rfl
  next out =>
    cases h : d.get n id with
    | none => rfl
    | some xs => exact False.elim (out (Dictionary.available.mp ⟨_,Dictionary.get_iff.mp h⟩))

/-- Rotate intervals of sizes start and size. The common suffix is fixed. -/
def translate (start size id : Nat) : Nat :=
  if id < size then start+id
  else if id < size+start then id-size else id

theorem flip (n : Nat) (a : List Dictionary) (d : Dictionary) (b : List Dictionary) (id : Nat) :
    lookup n (d :: (a ++ b)) id =
    lookup n (a ++ d::b) (translate (mass n a) (d.capacity n) id) := by
  rw [lookup,lookup_append,lookup_append,translate]
  split
  next head =>
    rw [ite_eq_right (by omega),lookup,Nat.add_sub_cancel_left,ite_eq_left head]
  next past =>
    by_cases before : id < d.capacity n + mass n a
    · have lt : id-d.capacity n < mass n a := by omega
      rw [ite_eq_left before,ite_eq_left lt,ite_eq_left lt]
    · have after : ¬id - d.capacity n < mass n a := by omega
      rw [ite_eq_right before,ite_eq_right after,ite_eq_right (by omega),lookup,
        ite_eq_right (by omega),Nat.sub_sub,Nat.sub_sub,Nat.add_comm]

theorem split_around (ds : List Dictionary) (i : Nat) (lt : i < ds.length) :
    ds = ds.take i ++ ds[i] :: ds.drop (i+1) := by
  have eq := List.take_append_drop i ds
  rw [List.drop_eq_getElem_cons lt] at eq
  exact eq.symm

theorem mapped (n : Nat) (ds : List Dictionary) (i : Nat) (lt : i < ds.length) (id : Nat) :
    lookup n (ds[i] :: ds.eraseIdx i) id =
      lookup n ds (translate (mass n (ds.take i)) (ds[i].capacity n) id) := by
  rw [List.eraseIdx_eq_take_drop_succ,flip,← split_around ds i lt]

theorem range (n : Nat) (ds : List Dictionary) (i : Nat) (lt : i < ds.length) (id : Nat) :
    translate (mass n (ds.take i)) (ds[i].capacity n) id < mass n ds ↔ id < mass n ds := by
  have total := congrArg (mass n) (split_around ds i lt)
  rw [mass_append,mass] at total
  unfold translate
  split
  · omega
  split <;> omega

end RCompress.Shared.Routing
