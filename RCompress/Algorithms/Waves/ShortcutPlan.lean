import RCompress.Algorithms.Waves.HistoryBreakpoints
import RCompress.Algorithms.Waves.CeilingSearch

namespace RCompress.LZ.Wave.Rebase.Policy

def limit (ts : List Token) (menu : List Mode) (allowed : Nat) :=
  min allowed (Bounds.ceilingFor (Local.widest menu) ts)

def query (ts : List Token) (menu : List Mode) (f : Fee) (budget allowed : Nat) :=
  let hi := limit ts menu allowed
  let result := select (Local.widest menu) hi ts menu f budget
  (if result.1 ≤ hi then some result.1 else none,result.2)

variable {ts : List Token} {menu : List Mode} {allowed budget c : Nat} {f : Fee}
    {p : Limits} {h out : Bytes}

theorem truncate (valid : Expands p h ts out) (le : c ≤ allowed)
    (ok : Within ts menu f budget c) :
    ∃ k, k ≤ c ∧ k ≤ limit ts menu allowed ∧ Within ts menu f budget k := by
  have room : required ts ≤ c := by obtain ⟨_,ok,_⟩ := ok;exact ok.required_le
  obtain ⟨k,hit,bound,same⟩ := Bounds.represents (w := Local.widest menu) valid room le
  have cap := Bounds.ceiling_le valid hit
  have enough := ((Bounds.keys_iff valid).mp hit).1
  have width : ∀ m ∈ menu, m.width ≤ Local.widest menu := fun m h => (Local.contains menu m h).1
  exact ⟨_,bound,Nat.le_min.mpr ⟨Nat.le_trans bound le,cap⟩,
    (Bounds.preserve valid room enough same width).mp ok⟩

theorem probes {k : Nat} (fit : max (Local.widest menu) 1 < 2^k) :
    (query ts menu f budget allowed).2 ≤ k := by
  have cap : limit ts menu allowed ≤ required ts + (Local.widest menu - 1) :=
    Nat.le_trans (Nat.min_le_right ..) (Nat.min_le_right ..)
  exact calls (by omega)

def Minimum (ts : List Token) (menu : List Mode) (f : Fee) (budget allowed c : Nat) :=
  c ≤ allowed ∧ Within ts menu f budget c ∧
    ∀ d, d ≤ allowed → Within ts menu f budget d → c ≤ d

theorem result (valid : Expands p h ts out) (menu : List Mode) (f : Fee) (budget allowed : Nat) :
    match (query ts menu f budget allowed).1 with
    | none => ¬ Within ts menu f budget allowed
    | some c => Minimum ts menu f budget allowed c := by
  let w := Local.widest menu
  let hi := limit ts menu allowed
  have cap : hi ≤ allowed := Nat.min_le_left ..
  change (match (if (select w hi ts menu f budget).1 ≤ hi then
      some (select w hi ts menu f budget).1 else none) with
    | none => ¬ Within ts menu f budget allowed
    | some c => Minimum ts menu f budget allowed c)
  by_cases enough : required ts ≤ hi
  · have width : ∀ m ∈ menu, m.width ≤ w := fun m h => (Local.contains menu m h).1
    have ⟨lo,upper,yes⟩ := correct valid width enough f budget
    by_cases hit : (select w hi ts menu f budget).1 ≤ hi
    · rw [ite_eq_left hit]
      refine ⟨Nat.le_trans hit cap,(yes _ hit).mpr (Nat.le_refl _),?_⟩
      intro d le good
      obtain ⟨k,a,b,great⟩ := truncate valid le good
      exact Nat.le_trans ((yes k b).mp great) a
    · rw [ite_eq_right hit]
      intro good
      obtain ⟨k,_,b,great⟩ := truncate valid (Nat.le_refl _) good
      exact hit (Nat.le_trans ((yes k b).mp great) b)
  · have past : hi+1 ≤ required ts := by omega
    have eq : select w hi ts menu f budget = (required ts,0) := by
      rw [select,Search.jump,ite_eq_left past]
    rw [eq]
    simp only [ite_eq_right enough]
    intro good
    obtain ⟨_,_,bound,_,ok,_⟩ := truncate valid (Nat.le_refl _) good
    exact enough (Nat.le_trans ok.required_le bound)

end RCompress.LZ.Wave.Rebase.Policy
