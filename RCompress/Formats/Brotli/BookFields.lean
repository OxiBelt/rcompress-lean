import RCompress.Formats.Brotli.Rebook

namespace RCompress.Brotli.Bridge
open Wire

def fields (n : Nat) : Grammar (List Nat × Bool) := do
  let count ← Grammar.field 2
  let ids ← Grammar.fields (alphabetBits n) (count+1)
  let skew ← if count = 3 then Grammar.bit else pure false
  return (ids,skew)

variable {n m : Nat} {ids : List Nat} {skew : Bool} {bs r : Bits} {c : Code}

theorem recover (read : (fields n).run bs = some ((ids,skew),r)) :
    (1 ≤ ids.length ∧ ids.length ≤ 4) ∧ (ids.length ≠ 4 → skew = false) ∧
    bs = simpleBits n ids skew ++ r := by
  rw [fields,Grammar.run_bind,Grammar.run_field] at read
  obtain ⟨⟨k,a⟩,head,more⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨lt,rfl⟩ := readLow_iff.mp head
  dsimp only at more
  rw [Grammar.run_bind] at more
  obtain ⟨⟨xs,b⟩,got,last⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨len,_,rfl⟩ := readFields_iff.mp got
  dsimp only at last
  split at last
  next full =>
    cases b with
    | nil => contradiction
    | cons bit rest =>
      simp only [Grammar.run_bind,Grammar.run_bit,Option.bind_some,Grammar.run_pure] at last
      cases last
      refine ⟨by omega,by intro;omega,?_⟩
      simp [simpleBits,len,full,List.append_assoc]
  next short =>
    simp only [Grammar.run_bind,Grammar.run_pure,Option.bind_some] at last
    cases last
    refine ⟨by omega,fun _ => rfl,?_⟩
    simp [simpleBits,len,show k+1 ≠ 4 by omega,List.append_assoc]

theorem fields_read (few : 1 ≤ ids.length ∧ ids.length ≤ 4)
    (choice : ids.length ≠ 4 → skew = false) (ok : simpleBook n ids skew = some c)
    (tail : Bits) : (fields n).run (simpleBits n ids skew ++ tail) = some ((ids,skew),tail) := by
  have all := (Bounded.limited_ids few ok).mp (simple_bound ok)
  have fit : ids.length - 1 < 2^2 := by omega
  have get (xs : Bits) : (Grammar.fields (alphabetBits n) (ids.length-1+1)).run
      (putFields (alphabetBits n) ids ++ xs) = some (ids,xs) :=
    readFields_iff.mpr ⟨by omega,fun i h =>
      alphabet_fits (of_decide_eq_true (List.all_eq_true.mp all i h)),rfl⟩
  by_cases big : ids.length = 4
  · rw [big] at get
    simp only [fields,simpleBits,List.append_assoc,big,↓reduceIte,List.singleton_append,
      Grammar.run_bind,Grammar.run_field,readLow_emit (by decide : 4-1 < 2^2),
      Option.bind_some,get,Grammar.run_bit,Grammar.run_pure]
  · have eq : ids.length-1 ≠ 3 := by omega
    simp only [fields,simpleBits,List.append_assoc,big,↓reduceIte,List.nil_append,
      Grammar.run_bind,Grammar.run_field,readLow_emit fit,Option.bind_some,get,eq,
      Grammar.run_pure,choice big]

theorem simple_iff :
    (simple n).run bs = some (c,r) ↔
    ∃ xs shape, (fields n).run bs = some ((xs,shape),r) ∧ simpleBook n xs shape = some c := by
  rw [simple,Grammar.run_bind,Grammar.run_field]
  simp only [fields,Grammar.run_bind,Grammar.run_field]
  cases readLow 2 bs with
  | none => simp
  | some head =>
    obtain ⟨k,a⟩ := head
    simp only [Option.bind_some]
    cases (Grammar.fields (alphabetBits n) (k+1)).run a with
    | none => simp
    | some data =>
      obtain ⟨xs,b⟩ := data
      simp only [Option.bind_some]
      split
      · cases b with
        | nil => simp [Grammar.bit]
        | cons bit rest =>
          simp only [Grammar.run_bind,Grammar.run_bit,Option.bind_some,require_iff,
            Grammar.run_pure,Option.some.injEq,Prod.mk.injEq]
          grind
      · simp only [Grammar.run_bind,Grammar.run_pure,Option.bind_some,require_iff,
          Option.some.injEq,Prod.mk.injEq]
        grind

/-- The compiler may validate simple leaves at the smaller alphabet
    without ever constructing the larger book. -/
theorem common (few : 1 ≤ ids.length ∧ ids.length ≤ 4) :
    simpleBook (min n m) ids skew = some c ↔ simpleBook n ids skew = some c ∧ c.Limited m := by
  constructor
  · intro ok
    have cap := simple_bound ok
    exact ⟨(simple_transport few ok).mpr (fun i h => (Nat.lt_min.mp (cap i h)).1),
      fun i h => (Nat.lt_min.mp (cap i h)).2⟩
  · rintro ⟨ok,small⟩
    exact (simple_transport few ok).mpr
      (fun i h => Nat.lt_min.mpr ⟨simple_bound ok i h,small i h⟩)

end RCompress.Brotli.Bridge
