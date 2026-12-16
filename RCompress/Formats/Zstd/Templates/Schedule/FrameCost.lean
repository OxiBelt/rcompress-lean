import RCompress.Formats.Zstd.Templates.Schedule.PlannedFrame

namespace RCompress.Zstd.Templates.Schedule
open Huffman

/-- Competitors choose any raw or RLE spelling, or any valid template
    plan. Even redundant transmissions of the current tree are allowed. -/
inductive Physical : State → List Bytes → List Block → Prop where
  | nil (s) : Physical s [] []
  | basic {s x xs b bs} :
    Plain b x → b.last = xs.isEmpty → Physical s xs bs → Physical s (x::xs) (b::bs)
  | table {s x xs bs} (p : Plan) :
    p.valid (tracks s).tree x → Physical (some p.origin) xs bs →
    Physical s (x::xs) (p.block xs.isEmpty x::bs)

variable {s : State} {chunks : List Bytes} {bs : List Block}

theorem distinct {a : Origin} (old : (tracks s).tree = some (Pairs.book a)) :
    s = some a := by
  cases s with
  | none => contradiction
  | some b =>
    have eq : Pairs.book b = Pairs.book a := Option.some.inj old
    exact ((Pairs.identify_iff.mpr (rfl : Pairs.book b = Pairs.book b)).symm.trans
      (Pairs.identify_iff.mpr eq))

theorem physical {ms : List Mark} {n : Nat} (h : Route s (jobs chunks) ms n) :
    Physical s chunks (render s ms chunks.length chunks) := by
  induction chunks generalizing s ms n with
  | nil => exact .nil _
  | cons x xs ih =>
    change Route s (job x :: jobs xs) ms n at h
    rw [List.length_cons,render,Nat.add_sub_cancel]
    cases h with
    | keep tail =>
      rw [miss tail]
      exact .basic (select_plain ..) (select_last ..) (ih tail)
    | @use _ _ _ rest _ a hit tail =>
      have eq : (jobs xs).length = xs.length := List.length_map _
      rw [eq,pull,ite_eq_left rfl]
      exact .table (plan s a) (permitted hit s) (ih tail)

theorem useBound {x : Bytes} {p : Plan} (ok : p.valid (tracks s).tree x) (last : Bool) :
    (job x).reuse+charge s p.origin ≤ (p.block last x).bytes.length := by
  obtain ⟨a,fresh⟩ := p
  have costs := blockPrices a x last
  cases fresh
  · have e := distinct (s := s) (ok.2 rfl)
    subst s
    simp only [charge,ite_true,Nat.add_zero,costs.1]
    exact Nat.le_refl _
  · rw [costs.2]
    exact Nat.add_le_add_left costBound.1 _

theorem projects (enc : Physical s chunks bs) :
    ∃ ms k, Route s (jobs chunks) ms k ∧ k ≤ (Group.body bs).length := by
  induction enc with
  | nil => exact ⟨[],0,.nil _,Nat.le_refl 0⟩
  | @basic s x xs b bs plain _ _ ih =>
    obtain ⟨ms,n,path,le⟩ := ih
    refine ⟨ms,_,.keep path,?_⟩
    rw [Group.body,List.flatMap_cons,List.length_append]
    exact Nat.add_le_add (select_min plain false) le
  | @table s x xs bs p valid _ ih =>
    obtain ⟨ms,n,path,le⟩ := ih
    refine ⟨_,_,.use (a := p.origin) (inRange.mpr valid.1) path,?_⟩
    rw [Group.body,List.flatMap_cons,List.length_append]
    exact Nat.add_le_add (useBound valid _) le

theorem bestWire (fits : Fits chunks) :
    Physical none chunks (render none (log chunks) chunks.length chunks) ∧
    ∀ other, Physical none chunks other → (frame chunks).length ≤ (wrap other).length := by
  refine ⟨physical (minimum chunks).1,?_⟩
  intro other rival
  obtain ⟨ms,k,path,le⟩ := projects rival
  have six : plainHeader.bytes.length = 6 := by decide +kernel
  rw [forecast fits,wrap,List.length_append,six]
  exact Nat.add_le_add_left (Nat.le_trans ((minimum chunks).2 _ _ path) le) 6

end RCompress.Zstd.Templates.Schedule
