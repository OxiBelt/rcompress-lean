import RCompress.Formats.Container.Batch

namespace RCompress.Container.Repeats

def slot (tag : Label) :=
  let a := tag.1.toNat
  let b := tag.2.toNat
  if 65 ≤ a ∧ a ≤ 90 ∧ 65 ≤ b ∧ b ≤ 90 then (a-65)*26 + (b-65)
  else if a = 105 ∧ b = 100 then 676
  else if a = 109 ∧ b = 116 then 677
  else 678 + a*256 + b

theorem slot_inj {x y : Label} (eq : slot x = slot y) : x = y := by
  apply Prod.ext <;> apply UInt8.toNat_inj.mp
  all_goals
    have := x.2.toNat_lt
    have := y.2.toNat_lt
    simp only [slot] at eq
    split at eq <;> (repeat' first | omega | split at eq)

theorem slot_range {role : Role} {f : MetaField} (ok : f.Valid role) :
    slot f.code < 678 := by
  rcases ok.2 with ⟨x,y⟩ | ⟨_,⟨name,_⟩ | ⟨time,_⟩⟩
  · unfold MetaField.upper at x y
    rw [MetaField.code]
    simp only [slot]
    rw [ite_eq_left (And.intro x.1 (And.intro x.2 y))]
    omega
  · have eq := eq_of_beq name
    rw [eq];decide
  · have eq := eq_of_beq time
    rw [eq];decide

def addBit (acc : Nat) (field : MetaField) := acc ||| 2^slot field.code

def collect (start : Nat) (items : List Record) :=
  items.foldl (fun v r => r.fields.foldl addBit v) start

theorem collect_eq (start : Nat) (items : List Record) :
    collect start items = (items.flatMap Record.fields).foldl addBit start := by
  induction items generalizing start with
  | nil => rfl
  | cons r items ih =>
    rw [collect,List.foldl_cons,← collect,ih,List.flatMap_cons,List.foldl_append]

theorem visit (start : Nat) (fields : List MetaField) (tag : Label) :
    (fields.foldl addBit start).testBit (slot tag) = true ↔
    start.testBit (slot tag) = true ∨ ∃ f ∈ fields, f.code = tag := by
  induction fields generalizing start with
  | nil => simp
  | cons f fs ih =>
    rw [List.foldl_cons,ih,addBit,Nat.testBit_or,Nat.testBit_two_pow]
    simp only [Bool.or_eq_true,decide_eq_true_eq,
      show slot f.code = slot tag ↔ f.code = tag from ⟨slot_inj,congrArg _⟩,List.mem_cons]
    grind

def maskChoice (items : List Record) : Selection :=
  let bits := collect 0 items
  fun label => bits.testBit (slot label)

theorem mask_exact (items : List Record) : maskChoice items = selected items := by
  funext tag
  apply Bool.eq_iff_iff.mpr
  simp only [maskChoice,collect_eq,visit,Nat.zero_testBit,Bool.false_eq_true,false_or,selected_iff,
    List.mem_flatMap]
  grind

set_option exponentiation.threshold 700 in
theorem width (items : List Record)
    (ok : ∀ a ∈ items, ∀ f ∈ a.fields, ∃ role, f.Valid role) :
    collect 0 items < 2^678 := by
  rw [collect_eq]
  have step (fields : List MetaField) (v : Nat) (small : v < 2^678)
      (valid : ∀ f ∈ fields, slot f.code < 678) :
      fields.foldl addBit v < 2^678 := by
    induction fields generalizing v with
    | nil => exact small
    | cons f fs ih =>
      obtain ⟨ft,rest⟩ := List.forall_mem_cons.mp valid
      exact ih _ (Nat.or_lt_two_pow small (Nat.pow_lt_pow_right (by decide) ft)) rest
  refine step _ _ (Nat.two_pow_pos _) ?_
  intro f mem
  obtain ⟨a,inList,inRow⟩ := List.mem_flatMap.mp mem
  obtain ⟨_,h⟩ := ok a inList f inRow
  exact slot_range h

def fast (originals copies : List Record) :=
  copies.isEmpty || checkPairs (maskChoice copies) originals copies

theorem fast_iff {xs ys : List Record} : fast xs ys = true ↔ Valid xs ys := by
  rw [fast,mask_exact,← check_iff,check]

def ready (s : Collection) :=
  let items := s.notes.reverse
  s.active.isNone && fast (items.filterMap original) (items.filterMap echo)

theorem ready_iff {s : Collection} : ready s = true ↔ s.Approved := by
  simp only [ready,Bool.and_eq_true,Option.isNone_iff_eq_none,fast_iff,Collection.Approved,Consistent]

end RCompress.Container.Repeats
