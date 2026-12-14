import RCompress.Core.GroupWord

namespace RCompress.Brotli.Common.Witness
open Retention Resize

def dictionary := 2^62-16
def count := 2^62-2*2^56
abbrev Family := Fin 46 × Fin count

def level (v : Family) := v.1.val+10
def cut (v : Family) := 2^56+v.2.val
def start (v : Family) := size (level v)
def site (v : Family) : Site := ⟨start v+cut v,start v+dictionary+1⟩
def sample (v : Family) := Client.source (level v) 62 dictionary [site v]

theorem parameters (v : Family) :
    10 ≤ level v ∧ level v ≤ 55 ∧
      2^(level v) < cut v ∧ cut v ≤ dictionary ∧ cut v ≤ size 62 - start v := by
  have low : 10 ≤ level v := Nat.le_add_left ..
  have hi : level v ≤ 55 := by unfold level;omega
  have power := Nat.pow_le_pow_right (by decide : 0 < 2) hi
  have ok := v.2.isLt
  unfold count at ok
  unfold dictionary cut start size
  omega

theorem valid (v : Family) : Valid dictionary [sample v] := by
  obtain ⟨lo,hi,_⟩ := parameters v
  rw [Valid,List.forall_mem_singleton]
  exact Client.source_valid lo (by omega) (Nat.le_refl _) _ _

theorem value (v : Family) :
    (sample v).budget = ⟨start v,0,false,.one (cut v)⟩ := by
  obtain ⟨_,_,less,le,_⟩ := parameters v
  have origin : (observe (start v) dictionary (site v)) =
      ⟨start v,0,false,.one (cut v)⟩ := by
    simp only [observe,site,Nat.min_eq_left (Nat.le_add_right ..),Nat.add_sub_cancel_left]
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  change accumulate (start v) dictionary [site v] = _
  rw [accumulate_eq,canonical,collect,collect,Retention.stop,origin]
  simp [Budget.compact,Words.compact,le]

theorem test_shape (x : Client) (d t : Nat)
    (val : x.budget = ⟨size x.initial,0,false,.one t⟩)
    (pos : 0 < t) (le : t ≤ d) (room : t ≤ size x.cap - size x.initial) :
    x.test d = ⟨t,.atLevel x.initial,.free⟩ := by
  have cap : x.allowance d = t := by
    rw [Client.allowance,val]
    simp only [Budget.credit,Nat.sub_zero,Nat.min_eq_left le]
    exact Nat.min_eq_left room
  simp [Client.test,Client.noWords,cap,val,Budget.movable,Words.movable,pos,
    Budget.credit,Budget.plateau,le,Nat.min_eq_left le]

theorem test (v : Family) : (sample v).test dictionary =
    ⟨cut v,.atLevel (level v),.free⟩ := by
  obtain ⟨_,_,less,le,room⟩ := parameters v
  exact test_shape (sample v) dictionary (cut v) (value v)
    (Nat.lt_of_le_of_lt (Nat.zero_le _) less) le room

theorem distinguish (v : Family) (c : Nat) :
    Supports dictionary c [sample v] ↔
    c = 0 ∨ c = cut v ∨ (c < cut v ∧ Gap (level v) c) := by
  rw [Supports,List.forall_mem_singleton,← Client.truth (List.forall_mem_singleton.mp (valid v)),test]
  have le := (parameters v).2.2.2.1
  by_cases zero : c = 0
  · subst c; simp [Test.admit]
  have pos := Nat.pos_of_ne_zero zero
  rw [Test.positive _ pos]
  simp only [Test.atCut]
  by_cases eq : c = cut v
  · subst c; simp [le,Anchor.accepts]
  · simp [eq,Anchor.accepts,decide_gap pos,zero]
    by_cases existsGap : Gap (level v) c <;> simp [existsGap] <;> omega

end RCompress.Brotli.Common.Witness
