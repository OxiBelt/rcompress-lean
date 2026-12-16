import RCompress.Formats.Deflate.Learned.DistanceWitness

namespace RCompress.Deflate.Learned.Explore
open PrefixCode RCompress.Deflate.Dynamic

/-- Enumerate omissions in descending order without constructing a
    power set of all symbols. -/
def omissions (n k : Nat) : List (List Nat) :=
  match n with
  | 0 => if k == 0 then [[]] else []
  | a+1 => if k == 0 then [[]] else
    ((omissions a (k-1)).map fun xs => a::xs) ++ omissions a k

def cost (skip j : Nat) := if j+1 < skip then j+1 else j+2

def attempt (missing : List Nat) (skip : Nat) :=
  ((List.range 30).filter (fun j => !missing.contains j)).zipIdx.map fun (i,j) =>
    cost skip j - extra i

def assign (missing : List Nat) (skip : Nat) :=
  (List.range 30).map fun i =>
    let before := missing.countP fun k => k < i
    if missing.contains i then 0 else cost skip (i-before) - extra i

def exact (ws : List Nat) := decide (PrefixCode.Fits ws 15 ∧ used ws 15 = 2^15)

theorem usable {ws : List Nat} (hit : exact ws) :
    ∃ b : Books, b.literals = Dynamic.dense.literals ∧ b.distances = ws ∧
      Legal .complete b.literals b.distances := by
  have ⟨fit,complete⟩ := of_decide_eq_true hit
  exact ⟨⟨_,_,Dynamic.dense.left,fit⟩,rfl,rfl,
    dense_legal.1,dense_legal.2.1,.inr (.inl complete)⟩

theorem found : assign [29,27,25] 4 = Extreme.widths ++ [0] ∧
    exact (assign [29,27,25] 4) ∧
    attempt [29,27,25] 4 = Extreme.widths.filter (· != 0) := by
  decide +kernel

theorem ordered {i j : Nat} (skip : Nat) (lt : i < j) : cost skip i < cost skip j := by
  unfold cost;repeat' first | omega | split

end RCompress.Deflate.Learned.Explore
