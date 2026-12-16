import RCompress.Formats.Zstd.Joint.FeasibleBasis

namespace RCompress.Zstd.Joined.Stored.Compact.Context
open Box

structure Table where
  ls : List Peak
  cs : List Peak
  ps : List Peak
  deriving Repr, Inhabited

def cache (u : Bool) (i : Nat) (x y : Ledger) : Table :=
  ⟨(literalsFor u i x y).map fun p =>
     ⟨p,adjustment (litKind u) x.state.key.lit y.state.key.lit p⟩,
   (copiesFor i x).map fun p =>
     ⟨p,adjustment .sequences x.state.key.seq y.state.key.seq p⟩,
   (trailingFor i x y).map fun p =>
     ⟨p,excess x.state.late y.state.late p⟩⟩

def Margin (credit : Int) (l c p : Peak) := l.value+c.value+p.value ≤ credit

def Checks (i : Nat) (t : Table) (credit : Int) :=
  ∀ l ∈ t.ls, ∀ c ∈ t.cs, ∀ p ∈ t.ps, Active i l.pos c.pos p.pos → Margin credit l c p

def difference (x y : Ledger) : Int := (y.bits : Int)-x.bits

variable {i : Nat} {x y : Ledger} {u : Bool}

theorem samples :
    Checks i (cache u i x y) (difference x y) ↔
    ∀ l c p, sampled u i x y l c p → (eval u x l c p).le (eval u y l c p) := by
  simp only [Checks,cache,List.forall_mem_map,Margin,difference,le_iff,disadvantage]
  constructor
  · intro test l c p h
    have := test l h.1 c h.2.1 p h.2.2.1 h.2.2.2
    omega
  · intro test l a c b p d live
    have := test l c p ⟨a,b,d,live⟩
    omega

theorem cached : Lower u i x y ↔ accept u i x y ∧ Checks i (cache u i x y) (difference x y) := by
  rw [Lower,guard,samples,← covers,and_assoc]

def control (i : Nat) (t : Table) (credit : Int) :=
  t.ls.all fun l => t.cs.all fun c => t.ps.all fun p =>
    decide (Active i l.pos c.pos p.pos → l.value+c.value+p.value ≤ credit)

theorem evaluated {t : Table} {credit : Int} :
    control i t credit ↔ Checks i t credit := by
  simp only [control,List.all_eq_true,decide_eq_true_eq,Checks,Margin]

theorem elements (u : Bool) (i : Nat) (x y : Ledger) :
    let t := cache u i x y
    t.ls.length ≤ 5 ∧ t.cs.length ≤ 3 ∧ t.ps.length ≤ 73 ∧
    t.ls.length+t.cs.length+t.ps.length ≤ 81 := by
  obtain ⟨a,b,c⟩ := sizes u i x y
  simp only [cache,List.length_map]
  exact ⟨a,b,c,by omega⟩

end RCompress.Zstd.Joined.Stored.Compact.Context
