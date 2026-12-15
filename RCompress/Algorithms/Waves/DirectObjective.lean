import RCompress.Algorithms.Waves.DirectLabels
import RCompress.Algorithms.Waves.DirectReplay

namespace RCompress.LZ.Wave.Joint
open Direct

abbrev Domain := List Token → Prop

/-- Keep each query on its own fixed input and physical width.
    The two price coordinates are encoded units and issued waves. -/
abbrev Price := Nat × Nat

def Under (a b : Price) := a.1 ≤ b.1 ∧ a.2 ≤ b.2

instance (a b : Price) : Decidable (Under a b) := by unfold Under;infer_instance

theorem Under.eq {x y : Price} (a : Under x y) (b : Under y x) : x = y :=
  Prod.ext (Nat.le_antisymm a.1 b.1) (Nat.le_antisymm a.2 b.2)

theorem Under.trans {x y z : Price} (a : Under x y) (b : Under y z) : Under x z :=
  ⟨Nat.le_trans a.1 b.1,Nat.le_trans a.2 b.2⟩

structure Solution (σ τ : Type) where
  tokens : List Token
  code : Encoding σ τ
  price : Price
  deriving Repr, DecidableEq

namespace Solution

variable {σ τ : Type}

def order (σ τ : Type) : Preference (Solution σ τ) where
  le x y := Under x.price y.price
  dec := fun _ _ => inferInstance
  refl _ := ⟨Nat.le_refl _,Nat.le_refl _⟩
  trans := Under.trans

def tasks (w cap : Nat) (x : Solution σ τ) := Period.witness x.tokens w cap

def run (w cap : Nat) (h : Bytes) (x : Solution σ τ) :=
  perform [mode w] h (Shortcut.program cap x.tokens) (x.tasks w cap)

end Solution

variable {σ τ : Type}

/-- No restricted cut policy, chosen operand stream or greedy
    cost recurrence occurs in the objective. -/
def Attained (g : Tariff σ τ) (domain : Domain) (w cap : Nat) (p : Price) :=
  ∃ ts, domain ts ∧ g.Prices ts p.1 ∧ ∃ xs, Rebase.Program cap ts xs ∧
    ∃ tasks, Schedule [mode w] xs tasks ∧ tasks.length = p.2

def Efficient (g : Tariff σ τ) (domain : Domain) (w cap : Nat) (p : Price) :=
  Attained g domain w cap p ∧
  ∀ q, Attained g domain w cap q → Under q p → q = p

def Real (g : Tariff σ τ) (domain : Domain) (w cap : Nat) (x : Solution σ τ) :=
  domain x.tokens ∧ g.Encodes x.tokens x.code ∧ g.close x.code = some x.price.1 ∧
    Rebase.Program cap x.tokens (Shortcut.program cap x.tokens) ∧
    Schedule [mode w] (Shortcut.program cap x.tokens) (x.tasks w cap) ∧
    (x.tasks w cap).length = x.price.2

structure Answer (g : Tariff σ τ) (domain : Domain) (w cap : Nat)
    (xs : List (Solution σ τ)) : Prop where
  valid : ∀ x ∈ xs, Real g domain w cap x
  covers : ∀ q, Attained g domain w cap q → ∃ x ∈ xs, Under x.price q
  distinct : xs.Pairwise (Solution.order σ τ).apart

end RCompress.LZ.Wave.Joint

namespace RCompress.LZ.Wave.Joint
open Direct

variable {σ τ : Type} {g : Tariff σ τ} {domain : Domain} {w cap : Nat}
    {xs : List (Solution σ τ)} {x : Solution σ τ} {p : Price}

theorem Real.attained (ok : Real g domain w cap x) : Attained g domain w cap x.price := by
  obtain ⟨member,code,price,ops,live,count⟩ := ok
  exact ⟨_,member,⟨_,code,price⟩,_,ops,_,live,count⟩

theorem Real.execute (ok : Real g domain w cap x) {limits : Limits} {h out : Bytes}
    (valid : Expands limits h x.tokens out) :
    x.run w cap h = some out ∧ Rebase.demand (Shortcut.program cap x.tokens) ≤ cap := by
  obtain ⟨_,_,_,prog,live,_⟩ := ok
  exact ⟨live.execute (prog.read valid),prog.bounded⟩

theorem Answer.exact (ok : Answer g domain w cap xs) :
    p ∈ xs.map Solution.price ↔ Efficient g domain w cap p := by
  constructor
  · intro hit
    obtain ⟨x,mem,rfl⟩ := List.mem_map.mp hit
    refine ⟨(ok.valid x mem).attained,?_⟩
    intro q att le
    obtain ⟨y,seen,better⟩ := ok.covers q att
    have eq := (Solution.order σ τ).unique ok.distinct seen mem (better.trans le)
    subst y
    exact le.eq better
  · rintro ⟨att,minimal⟩
    obtain ⟨z,hit,le⟩ := ok.covers p att
    exact List.mem_map.mpr ⟨_,hit,minimal _ (ok.valid _ hit).attained le⟩

theorem Answer.prune (live : ∀ x ∈ xs, Real g domain w cap x)
    (total : ∀ q, Attained g domain w cap q → ∃ x ∈ xs, Under x.price q) :
    Answer g domain w cap ((Solution.order σ τ).prune xs) := by
  have ok := (Solution.order σ τ).basic xs
  refine ⟨fun x hit => live x (ok.valid _ hit),?_,ok.separate⟩
  intro p yes
  obtain ⟨z,hit,le⟩ := total p yes
  obtain ⟨y,seen,low⟩ := ok.covers z hit
  exact ⟨y,seen,Under.trans low le⟩

theorem Answer.unique (ok : Answer g domain w cap xs) :
    (xs.map (fun x => x.price.1)).Nodup ∧ (xs.map (fun x => x.price.2)).Nodup := by
  simp only [List.Nodup,List.pairwise_map]
  constructor <;> apply ok.distinct.imp <;> intro a b h
  all_goals
    change ¬ Under a.price b.price ∧ ¬ Under b.price a.price at h
    unfold Under at h
    omega

theorem Answer.size (ok : Answer g domain w cap xs) {limits : Limits} {h out : Bytes}
    (correct : ∀ ts, domain ts → Expands limits h ts out) : xs.length ≤ out.length+1 := by
  have sub : (xs.map (fun x => x.price.2)) ⊆ List.range (out.length+1) := by
    intro n hit
    obtain ⟨y,seen,rfl⟩ := List.mem_map.mp hit
    obtain ⟨mem,_,_,ops,yes,eq⟩ := ok.valid _ seen
    have len := Wave.size (ops.read (correct _ mem))
    rw [List.mem_range,← eq,len]
    exact Nat.lt_succ_of_le yes.count.2
  have len := ok.unique.2.length_le_of_subset sub
  rwa [List.length_map,List.length_range] at len

end RCompress.LZ.Wave.Joint
