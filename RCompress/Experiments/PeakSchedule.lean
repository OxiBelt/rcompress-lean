import RCompress.Experiments.PeakCoding

namespace RCompress.Brotli.Limit.Peak
open Wire

def switchBits := typeCode.word 1 ++ (countCode.word 0 ++ low 2 0)

def rule (n k : Nat) : Category :=
  {size := 256, codes := some ⟨typeCode,countCode⟩, previous := if n = 0 then 1 else n-1,
   current := n, remaining := k, seen := (List.range (n+1)).reverse}

def Move (a b : Category) (u : Bits) :=
  b.current < 256 ∧ ∀ r, a.request.run (u++r) = some (b,r)

theorem initial : rule 0 16625 = largeCategory := rfl

theorem stay {n : Nat} (valid : n < 256) (k : Nat) :
    Move (rule n (k+1)) (rule n k) [] :=
  ⟨valid,fun _ => by simp [Category.request,rule]⟩

theorem singleCount (r : Bits) :
    (blockCount countCode).run (countCode.word 0 ++ (low 2 0 ++ r)) = some (1,r) := by
  have active : countCode.Active 0 := book_active completeCounts (by decide +kernel)
  have shape : (band blockCounts blocks_ok 0).accepts 1 (low 2 0) :=
    ⟨⟨1,4,2⟩,by decide,by decide,by decide,field_iff.mpr ⟨by decide,rfl⟩⟩
  rw [blockCount,Grammar.run_bind,Code.consume active,Option.bind_some]
  exact Grammar.run_append _ shape _

set_option maxRecDepth 4096 in
theorem change {n : Nat} (valid : n+1 < 256) :
    Move (rule n 0) (rule (n+1) 0) switchBits := by
  have active : typeCode.Active 1 := by unfold typeCode;exact pair_ready (n := 258) (i := 1) (by decide)
  have shifted : nextType (rule n 0) 1 = n+1 := Nat.mod_eq_of_lt valid
  have eq : (rule n 0).change (n+1) 1 = rule (n+1) 0 := by
    have absent : n+1 ∉ (List.range (n+1)).reverse := by simp
    simp only [Category.change,rule,absent,↓reduceIte,Nat.succ_ne_zero,Nat.add_sub_cancel]
    rw [List.range_succ (n := n+1),List.reverse_append];rfl
  refine ⟨valid,?_⟩
  intro r
  rw [switchBits,List.append_assoc,List.append_assoc,Category.request]
  have codes : (rule n 0).codes = some ⟨typeCode,countCode⟩ := rfl
  simp only [codes,show (rule n 0).remaining = 0 from rfl,ne_eq,not_true_eq_false,↓reduceIte,
    Grammar.run_bind,Code.consume active,Option.bind_some,singleCount,shifted,
    show (rule n 0).size = 256 from rfl,valid,show 0 < 1 by decide,
    show n+1 ≠ (rule n 0).current by change n+1 ≠ n;omega,not_false_eq_true,and_self,eq,Grammar.run_pure]

inductive Visits : Category → List Bits → Category → Prop where
  | nil (s : Category) : Visits s [] s
  | cons {s t u a xs} : Move s t a → Visits t xs u → Visits s (a::xs) u

theorem Visits.append {a b c : Category} {xs ys : List Bits}
    (x : Visits a xs b) (y : Visits b ys c) : Visits a (xs++ys) c := by
  induction x with
  | nil => exact y
  | cons first _ ih => exact .cons first (ih y)

theorem first (n : Nat) : Visits (rule 0 n) (List.replicate n []) (rule 0 0) := by
  induction n with
  | zero => exact .nil _
  | succ n ih => rw [List.replicate_succ];exact .cons (stay (by decide) _) ih

theorem rest (n : Nat) (small : n < 256) :
    Visits (rule 0 0) (List.replicate n switchBits) (rule n 0) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    have trail : Visits (rule n 0) [switchBits] (rule (n+1) 0) := .cons (change small) (.nil _)
    rw [show List.replicate (n+1) switchBits = List.replicate n switchBits ++ [switchBits]
      from List.replicate_append_replicate.symm]
    exact (ih (by omega)).append trail

def schedule := List.replicate 16625 ([] : Bits) ++ List.replicate 255 switchBits

theorem reaches : Visits largeCategory schedule (rule 255 0) :=
  (first 16625).append (rest 255 (by decide))

theorem covered : (rule 255 0).covered = true := by
  unfold Category.covered
  rw [List.all_eq_true]
  intro i h
  simpa [rule,List.contains_iff_mem] using h

end RCompress.Brotli.Limit.Peak
