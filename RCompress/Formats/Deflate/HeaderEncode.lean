import RCompress.Algorithms.HeaderDP
import RCompress.Formats.Deflate.Dynamic

namespace RCompress.Deflate.Dynamic
open Wire PrefixCode

def CountsOK (b : Books) :=
  257 ≤ b.literals.length ∧ b.literals.length ≤ 286 ∧
  1 ≤ b.distances.length ∧ b.distances.length ≤ 32

def directFields := [0,0,0] ++ List.replicate 16 4
def runFields := [2,2,2] ++ List.replicate 16 6
def balancedFields := List.replicate 13 4 ++ List.replicate 6 5

def menu := [directFields,runFields,balancedFields]

def directMeta (b : Books) : Metadata :=
  ⟨b.literals.length,b.distances.length,directFields,by decide +kernel⟩

theorem direct_active (b : Books) {w : Nat} (bound : w < 16) :
    (directMeta b).alphabet.active w := by
  have ok : (List.range 16).all (fun x => decide (0 < width (scatter directFields) x)) = true :=
    by decide +kernel
  change 0 < width (scatter directFields) w
  exact of_decide_eq_true (List.all_eq_true.mp ok _ (List.mem_range.mpr bound))

theorem direct_metadata {b : Books} (rule : Rule) (valid : CountsOK b) :
    (directMeta b).valid rule := by
  obtain ⟨l,r,d,e⟩ := valid
  refine ⟨l,r,d,e,by simp [directMeta,directFields],by simp [directMeta,directFields],?_,.inr ?_⟩
  · intro x h
    simp [directMeta,directFields] at h
    omega
  · change used (scatter directFields) 7 = 128
    decide +kernel

def plan (b : Books) (fields : List Nat) : Option Metadata :=
  if safe : Fits (scatter fields) 7 then some ⟨b.literals.length,b.distances.length,fields,safe⟩
  else none

instance (rule : Rule) (m : Metadata) : Decidable (m.valid rule) :=
  decidable_of_iff (257 ≤ m.literals ∧ m.literals ≤ 286 ∧ 1 ≤ m.distances ∧ m.distances ≤ 32 ∧
    4 ≤ m.fields.length ∧ m.fields.length ≤ 19 ∧ m.fields.all (· < 8) = true ∧
    (rule = .canonical ∨ used (scatter m.fields) 7 = 128))
    (by simp [Metadata.valid,List.all_eq_true])

def attempt (rule : Rule) (b : Books) (fields : List Nat) : Option Bits := do
  let m ← plan b fields
  if m.valid rule ∧ Legal rule b.literals b.distances then
    let encoded ← DP.optimize m.alphabet none (b.literals ++ b.distances)
    return m.bits ++ encoded
  else none

def write (rule : Rule) (b : Books) (trees : List (List Nat) := menu) : Option Bits :=
  (trees.filterMap (attempt rule b)).minOn? List.length

variable {b : Books} {rule : Rule} {trees : List (List Nat)} {fields : List Nat} {bits : Bits}

theorem attempt_sound (got : attempt rule b fields = some bits) :
    HeaderSpec rule b bits := by
  obtain ⟨m,h,e⟩ := Option.bind_eq_some_iff.mp got
  rw [plan] at h
  split at h
  next =>
    cases h
    split at e
    next ok =>
      obtain ⟨v,dp,done⟩ := Option.bind_eq_some_iff.mp e
      cases done
      exact .trees (meta_encoding.mpr ⟨ok.1,rfl⟩) rfl rfl ((DP.exact ..).1 _ dp) ok.2
    next => contradiction
  next => contradiction

theorem write_sound (got : write rule b trees = some bits) : HeaderSpec rule b bits := by
  obtain ⟨_,_,hit⟩ := List.mem_filterMap.mp (List.minOn?_mem got)
  exact attempt_sound hit

theorem write_best {m : Metadata} (mem : m.fields ∈ trees) (ok : m.valid rule)
    (l : b.literals.length = m.literals) (d : b.distances.length = m.distances)
    (valid : Legal rule b.literals b.distances)
    (candidate : Widths m.alphabet none (b.literals ++ b.distances) bits) :
    ∃ chosen, write rule b trees = some chosen ∧ chosen.length ≤ (m.bits ++ bits).length := by
  have first : plan b m.fields = some m := by
    simp only [plan,dite_eq_left m.safe,l,d]
  obtain ⟨xs,dp,le⟩ := (DP.exact ..).2 _ candidate
  have included : m.bits ++ xs ∈ trees.filterMap (attempt rule b) := by
    refine List.mem_filterMap.mpr ⟨m.fields,mem,?_⟩
    simp [attempt,first,ok,valid,dp]
  exact ⟨_,List.minOn?_eq_some_minOn (List.ne_nil_of_mem included),
    Nat.le_trans (List.apply_minOn_le_of_mem included) (by simp [le])⟩

theorem write_exists (counts : CountsOK b) (valid : Legal rule b.literals b.distances) :
    ∃ chosen, write rule b menu = some chosen ∧ HeaderSpec rule b chosen := by
  let m := directMeta b
  have ok : ∀ x ∈ b.literals ++ b.distances, x < 16 ∧ m.alphabet.active x := by
    intro x mem
    have bound : x ≤ 15 := (List.mem_append.mp mem).elim (b.left.2 x) (b.right.2 x)
    exact ⟨by omega,direct_active b (by omega)⟩
  obtain ⟨chosen,hit,_⟩ :=
    write_best (trees := menu) (m := m) (List.mem_cons_self ..)
      (direct_metadata rule counts) rfl rfl valid (direct_spec _ _ ok)
  exact ⟨chosen,hit,write_sound hit⟩

end RCompress.Deflate.Dynamic
