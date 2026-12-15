import RCompress.Algorithms.Waves.BandFolding
import RCompress.Algorithms.Waves.CheckedChoice

namespace RCompress.LZ.Wave.Rebase.Folded

open Policy

def query (ts : List Token) (menu : List Mode) (f : Fee) (budget allowed : Nat) :=
  let w := Local.widest menu
  let lo := required ts
  let hi := limit ts menu allowed
  let test := fun i => decide (lo ≤ i) &&
    (Shortcut.Bands.estimate i menu f ts).any (· ≤ budget)
  let region := fun i => Bounds.band w i (hi+1) ts
  let z := Search.jump test region lo (hi+1)
  (if z.1 ≤ hi then some z.1 else none,z.2)

def choose (ts : List Token) (menu : List Mode) (f : Fee) (budget allowed : Nat) :
    Option Choice := do
  let cap ← (query ts menu f budget allowed).1
  let path ← Local.plan menu f (Shortcut.program cap ts)
  return ⟨cap,path.cost,path.tasks⟩

def plan (p : Limits) (old credit : Nat) (ts : List Token) (menu : List Mode) (f : Fee)
    (budget allowed : Nat) : Answer :=
  if check p old credit ts then
    match choose ts menu f budget (min p.window allowed) with
    | none => .infeasible
    | some q => .chosen q
  else .refused

def read (p : Limits) (h : Bytes) (credit : Nat) (ts : List Token) (menu : List Mode)
    (f : Fee) (budget allowed : Nat) : Option Bytes :=
  match plan p h.length credit ts menu f budget allowed with
  | .chosen q => q.run menu h ts
  | _ => none

theorem query_eq (ts : List Token) (menu : List Mode) (f : Fee) (budget allowed : Nat) :
    query ts menu f budget allowed = Policy.query ts menu f budget allowed := by
  simp only [query,Policy.query,select,Shortcut.Bands.estimate_eq]
  rfl

theorem choice_eq (ts : List Token) (menu : List Mode) (f : Fee) (budget allowed : Nat) :
    choose ts menu f budget allowed = Policy.choose ts menu f budget allowed := by
  rw [choose,Policy.choose,query_eq]

theorem plan_eq (p : Limits) (old credit : Nat) (ts : List Token) (menu : List Mode)
    (f : Fee) (budget allowed : Nat) :
    plan p old credit ts menu f budget allowed = Policy.plan p old credit ts menu f budget allowed := by
  rw [plan,Policy.plan,choice_eq]
  cases Policy.choose ts menu f budget (min p.window allowed) <;> rfl

theorem read_eq (p : Limits) (h : Bytes) (credit : Nat) (ts : List Token) (menu : List Mode)
    (f : Fee) (budget allowed : Nat) :
    read p h credit ts menu f budget allowed = Policy.read p h credit ts menu f budget allowed := by
  rw [read,Policy.read,plan_eq]
  cases Policy.plan p h.length credit ts menu f budget allowed <;> rfl

variable {p : Limits} {h out : Bytes} {ts : List Token} {menu : List Mode}
    {credit budget allowed : Nat} {f : Fee}

theorem exact : read p h credit ts menu f budget allowed = some out ↔
    Expands p h ts out ∧ out.length ≤ credit ∧
      Within ts menu f budget (min p.window allowed) := by
  rw [read_eq,accept]

end RCompress.LZ.Wave.Rebase.Folded

namespace RCompress.LZ.Wave.Rebase.Folded

/-- Bound requested byte positions during price probes. The scan
    can return early when the mode menu is empty. Plan construction
    and final replay are counted separately. -/
def visits (p : Limits) (old credit : Nat) (ts : List Token) (menu : List Mode) (f : Fee)
    (budget allowed : Nat) :=
  if check p old credit ts then
    (query ts menu f budget (min p.window allowed)).2 * (ts.map Token.size).sum
  else 0

def levels (menu : List Mode) := (max (Local.widest menu) 1).log2+1

theorem cost (p : Limits) (h : Bytes) (credit : Nat) (ts : List Token) (menu : List Mode)
    (f : Fee) (budget allowed : Nat) :
    visits p h.length credit ts menu f budget allowed ≤ levels menu * credit := by
  rw [visits]
  split
  next yes =>
    rw [query_eq,← Wave.length]
    have pos : max (Local.widest menu) 1 ≠ 0 := by omega
    exact Nat.mul_le_mul (Policy.probes ((Nat.log2_lt pos).mp (Nat.lt_succ_self _)))
      (Wave.capacity yes).2.1
  next => exact Nat.zero_le _

theorem overall (jobs n perByte perRun runs : Nat) :
    jobs*runs*perRun < jobs*n*perByte ↔
      0 < jobs ∧ runs*perRun < n*perByte := by
  rw [Nat.mul_assoc,Nat.mul_assoc]
  by_cases pos : 0 < jobs
  · exact ⟨fun h => ⟨pos,Nat.lt_of_mul_lt_mul_left h⟩,fun h => Nat.mul_lt_mul_of_pos_left h.2 pos⟩
  · simp [show jobs = 0 by omega]

end RCompress.LZ.Wave.Rebase.Folded
