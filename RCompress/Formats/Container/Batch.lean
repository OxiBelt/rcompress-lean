import RCompress.Formats.Container.Repeats

namespace RCompress.Container.Collection

inductive Batch (key : HashKey) : Collection → List Content → Collection → Prop where
  | empty {s} : Batch key s [] s
  | cons {s c t cs u} : Accepts key s c t → Batch key t cs u → Batch key s (c::cs) u

def process (key : HashKey) (s : Collection) : List Content → Option Collection
  | [] => some s
  | c::cs => do
    let t ← add key s c
    process key t cs

variable {key : HashKey} {s t u : Collection} {cs left right : List Content}

theorem batch_iff : process key s cs = some t ↔ Batch key s cs t := by
  constructor
  · intro h
    induction cs generalizing s with
    | nil => cases h;exact .empty
    | cons c cs ih =>
      obtain ⟨_,first,tail⟩ := Option.bind_eq_some_iff.mp h
      exact .cons (add_iff.mp first) (ih tail)
  · intro h
    induction h with
    | empty => rfl
    | cons ok _ ih => simp [process,add_iff.mpr ok,ih]

theorem process_append (key : HashKey) (s : Collection) (xs ys : List Content) :
    process key s (xs ++ ys) = (process key s xs).bind fun t => process key t ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.cons_append,process,Option.bind_eq_bind,ih,Option.bind_assoc]

theorem Batch.append (a : Batch key s left t) (b : Batch key t right u) :
    Batch key s (left ++ right) u := by
  rw [← batch_iff,process_append,batch_iff.mpr a,Option.bind_some,batch_iff.mpr b]

theorem Batch.history (ok : Batch key s cs t) :
    t.bank.chunks = cs.reverse ++ s.bank.chunks := by
  induction ok with
  | empty => rfl
  | cons h _ ih => simp [ih,h.history]

theorem Batch.volume_bound (ok : Batch key s cs t) : t.volume ≤ s.volume + mass cs := by
  induction ok with
  | empty => exact Nat.le_refl _
  | @cons s c u cs t first _ ih =>
    have := first.budget
    have eq : mass (c::cs) = c.plain.length + mass cs := rfl
    rw [eq]
    omega

theorem visible_length (s : Collection) : s.visible.flatten.length ≤ s.volume := by
  have subset (rs : List Resource) :
      (((rs.filter fun r => !r.hidden).map Resource.plain).flatten).length ≤
      (rs.map (fun r => r.plain.length)).sum := by
    induction rs with
    | nil => simp
    | cons r rs ih =>
      simp only [List.length_flatten,List.map_map] at ih
      cases eq : r.hidden <;> simp [eq] <;> omega
  have lower := subset s.bank.resources.reverse
  rw [List.map_reverse,List.sum_reverse] at lower
  exact Nat.le_trans lower (Nat.le_add_right ..)

theorem Batch.visible_bound (ok : Batch key s cs t) :
    t.visible.flatten.length ≤ s.volume + mass cs :=
  Nat.le_trans (visible_length _) ok.volume_bound

def Approved (s : Collection) := s.active = none ∧ Repeats.Consistent s

def approved (s : Collection) := s.active.isNone && Repeats.consistent s

theorem approved_iff : approved s = true ↔ Approved s := by
  rw [approved,Bool.and_eq_true,Option.isNone_iff_eq_none,Repeats.consistent_iff,Approved]

end RCompress.Container.Collection
