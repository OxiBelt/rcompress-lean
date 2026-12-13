import RCompress.Formats.Brotli.BoundComplex
import RCompress.Formats.Brotli.DistanceCutoff
import RCompress.Formats.Brotli.Maps

namespace RCompress.Brotli.Bounded
open Wire

def allowed (p : Distances) (bits : Nat) (code : Code) : Bool :=
  !p.large || (List.range p.alphabet).all fun s =>
    decide (p.legalAt bits s) || !active code s

variable {p : Distances} {bits count : Nat} {c : Code} {cs : List Code} {xs rest : Bits}

/-- A limit on support substitutes for checking all possible symbols
    against their maximum represented distances. -/
theorem accepted (valid : p.Physical) (size : 13 ≤ bits) (bounded : c.Limited p.alphabet) :
    allowed p bits c = true ↔ c.Limited (p.cutoff bits) := by
  cases e : p.large with
  | false => simp [allowed,Distances.cutoff,e,bounded]
  | true =>
    rw [allowed,e]
    simp only [Bool.not_true,Bool.false_or,List.all_eq_true,List.mem_range,
      Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_eq_eq_not,Bool.not_true,
      Bool.eq_false_iff,ne_eq,active_iff]
    constructor
    · intro all s used
      exact (Distances.legal_cut valid size).mp ((all s (bounded s used)).resolve_right fun h => h used)
    · intro ok s _
      by_cases on : c.Active s
      · exact .inl ((Distances.legal_cut valid size).mpr (ok s on))
      · exact .inr on

theorem group {a b : Grammar Code} {check : Code → Bool}
    (each : ∀ data code tail, a.run data = some (code,tail) ↔
      b.run data = some (code,tail) ∧ check code)
    (k : Nat) (data : Bits) (books : List Code) (tail : Bits) :
    (Grammar.many a k).run data = some (books,tail) ↔
      (Grammar.many b k).run data = some (books,tail) ∧ books.all check := by
  induction k generalizing data books with
  | zero =>
    cases books <;> simp [Grammar.many]
  | succ k ih =>
    simp only [Grammar.many,Grammar.run_bind,Option.bind_eq_some_iff,
      Prod.exists,Grammar.run_pure,Option.some.injEq,Prod.mk.injEq]
    constructor
    · rintro ⟨x,mid,first,ys,last,later,rfl,rfl⟩
      obtain ⟨left,h⟩ := (each ..).mp first
      obtain ⟨right,t⟩ := (ih ..).mp later
      exact ⟨⟨_,_,left,_,_,right,rfl,rfl⟩,by simp [h,t]⟩
    · rintro ⟨⟨x,mid,first,ys,last,later,rfl,rfl⟩,ok⟩
      rw [List.all_cons,Bool.and_eq_true] at ok
      exact ⟨_,_,(each ..).mpr ⟨first,ok.1⟩,_,_,(ih ..).mpr ⟨later,ok.2⟩,rfl,rfl⟩

def original (p : Distances) (bits count : Nat) : Grammar (List Code) := do
  let books ← Grammar.many (prefixCode p.alphabet) count
  if books.all (allowed p bits) then return books else Grammar.reject

def fused (p : Distances) (bits count : Nat) : Grammar (List Code) :=
  if !p.large then Grammar.many (prefixCode p.alphabet) count
  else if p.postBits ≤ 3 ∧ p.direct ≤ 120 ∧ 13 ≤ bits then
    Grammar.many (limited p.alphabet (p.cutoff bits)) count
  else original p bits count

theorem fused_iff : (fused p bits count).run xs = some (cs,rest) ↔
    (Grammar.many (prefixCode p.alphabet) count).run xs = some (cs,rest) ∧ cs.all (allowed p bits) := by
  rw [fused]
  split
  next ordinary =>
    have ok : cs.all (allowed p bits) = true := List.all_eq_true.mpr
      (fun _ _ => by simp [allowed,ordinary])
    simp [ok]
  split
  next valid =>
    apply group
    intro data code tail
    rw [limited_iff (p.in_alphabet bits)]
    refine and_congr_right ?_
    intro read
    exact (accepted ⟨valid.1,valid.2.1⟩ valid.2.2 (prefix_limited read)).symm
  next =>
    rw [original,Grammar.run_bind]
    constructor
    · intro result
      obtain ⟨⟨x,t⟩,yes,done⟩ := Option.bind_eq_some_iff.mp result
      dsimp only at done
      split at done
      · cases done;exact ⟨yes,by assumption⟩
      · contradiction
    · rintro ⟨yes,ok⟩
      rw [yes,Option.bind_some]
      simp [ok]

end RCompress.Brotli.Bounded
