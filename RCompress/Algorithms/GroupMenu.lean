import RCompress.Cost.GroupEfficient

namespace RCompress.Brotli.Common

def ends (m : Nat) := if m = 0 then [0] else [0,m]

def Test.picks (v : Test) :=
  let m := v.last
  match v.interior with
  | .free => [m]
  | .blocked => ends m
  | .atLevel i => if m = 0 then [0] else 0::(gaps i (m-1) ++ [m])

variable {d c : Nat} {xs : List Client} {m : Use}

theorem Test.picks_iff (v : Test) :
    c ∈ v.picks ↔ v.admit c ∧ (v.interior = .free → c = v.last) := by
  rw [← normalize v c]
  dsimp only [picks,admit,atCut]
  cases anchor : v.interior with
  | free =>
    simp only [ite_self,Anchor.accepts,beq_iff_eq,Bool.or_eq_true,Bool.and_eq_true,
      decide_eq_true_eq,List.mem_singleton]
    grind
  | blocked =>
    by_cases zero : v.last = 0
    · simp [ends,zero,Anchor.accepts];grind
    by_cases eq : c = v.last
    · simp [ends,zero,eq,Anchor.accepts]
    · simp [ends,zero,eq,Anchor.accepts]
  | atLevel i =>
    by_cases zero : v.last = 0
    · simp [zero];grind
    by_cases eq : c = v.last
    · simp [zero,eq,Anchor.accepts]
    by_cases pos : c = 0
    · simp [pos,zero]
    simp [zero,eq,pos,Anchor.accepts,gaps_iff,decide_gap (Nat.pos_of_ne_zero pos)]
    grind

def menu (d : Nat) (xs : List Client) : Use → List Nat
  | .concurrent => (gather d xs).picks
  | .sequential =>
    let first := baseline d xs
    (gather d xs).picks.filter fun c => decide (first ≤ c)

theorem concurrent (ok : Valid d xs) :
    c ∈ (gather d xs).picks ↔ Efficient d xs .concurrent c := by
  rw [fold,Test.picks_iff,characterization ok,concurrent_iff ok,optimalCut,fold]

theorem menus (ok : Valid d xs) :
    c ∈ menu d xs m ↔ Efficient d xs m c := by
  cases m with
  | concurrent => exact concurrent ok
  | sequential =>
    simp only [menu,List.mem_filter,decide_eq_true_eq,concurrent ok,concurrent_iff ok,
      sequential_iff ok]
    refine ⟨fun h => ⟨h.1.1,h.2⟩,?_⟩
    rintro ⟨yes,ge⟩
    refine ⟨⟨yes,?_⟩,ge⟩
    intro noWords
    obtain ⟨last,high⟩ := optimal ok
    have eq := noWords_constant ((free ..).mp noWords) .sequential (optimalCut d xs) 0
    have le := (baseline_spec ok).2.2 _ last (Nat.le_of_eq eq)
    exact Nat.le_antisymm (high _ yes) (Nat.le_trans le ge)

end RCompress.Brotli.Common
