import RCompress.Formats.Zstd.Joint.CountCeilings
import RCompress.Formats.Zstd.Joint.PriceMaxima

namespace RCompress.Zstd.Joined.Stored.Compact.Context
open Box

def copiesFor (i : Nat) (x : Ledger) := copyTrials i x.state.key.seq

def literalsFor (u : Bool) (i : Nat) (x y : Ledger) :=
  ((copiesFor i x).map fun c => i-3*c) ++ rightEnds u y.state.key.lit

def trailingFor (i : Nat) (x y : Ledger) :=
  Pending.Merge.scan (i-4) x.state.late y.state.late

def sampled (u : Bool) (i : Nat) (x y : Ledger) (l c p : Nat) :=
  l ∈ literalsFor u i x y ∧ c ∈ copiesFor i x ∧ p ∈ trailingFor i x y ∧ Active i l c p

variable {l c p i : Nat} {u : Bool} {x y : Ledger}

theorem sizes (u : Bool) (i : Nat) (x y : Ledger) :
    (literalsFor u i x y).length ≤ 5 ∧ (copiesFor i x).length ≤ 3 ∧
    (trailingFor i x y).length ≤ 73 := by
  have small : (copiesFor i x).length ≤ 3 := copy_space ..
  refine ⟨?_,small,Pending.Merge.cap ..⟩
  rw [literalsFor,List.length_append,List.length_map]
  exact Nat.add_le_add_right small 2

theorem difficult (live : Active i l c p) (u : Bool) (x y : Ledger) :
    ∃ r d q, sampled u i x y r d q ∧
      disadvantage u x y l c p ≤ disadvantage u x y r d q := by
  obtain ⟨d,hd,first,_,gain⟩ := fewer live x.state.key.seq y.state.key.seq
  obtain ⟨r,hr,second,_,pay⟩ := larger first u x.state.key.lit y.state.key.lit
  have bound : p ≤ i-4 := by unfold Active at live;omega
  obtain ⟨q,hit,less,a,b⟩ := Pending.Bands.cover x.state.late y.state.late bound
  have same : excess x.state.late y.state.late q = excess x.state.late y.state.late p := by
    simp only [excess,a,b]
  refine ⟨r,d,q,⟨?_,hd,Pending.Merge.mem.mpr hit,?_⟩,?_⟩
  · apply List.mem_append.mpr
    exact (List.mem_cons.mp hr).imp_left
      (fun eq => List.mem_map.mpr ⟨d,hd,eq.symm⟩)
  · unfold Active at second ⊢;omega
  · unfold disadvantage
    rw [same]
    exact Int.add_le_add (Int.add_le_add pay gain) (Int.le_refl _)

theorem covers :
    (∀ l c p, Active i l c p → (eval u x l c p).le (eval u y l c p)) ↔
    ∀ l c p, sampled u i x y l c p → (eval u x l c p).le (eval u y l c p) := by
  refine ⟨fun h l c p hit => h l c p hit.2.2.2,?_⟩
  intro checks l c p live
  obtain ⟨r,d,q,mem,high⟩ := difficult live u x y
  exact (le_iff ..).mpr
    (Int.le_trans (Int.add_le_add_left high _) ((le_iff ..).mp (checks r d q mem)))

def reduced (u : Bool) (i : Nat) (x y : Ledger) :=
  accept u i x y &&
    (literalsFor u i x y).all fun l =>
    (copiesFor i x).all fun c =>
    (trailingFor i x y).all fun p =>
      decide (Active i l c p → (eval u x l c p).le (eval u y l c p))

theorem reduced_iff : reduced u i x y ↔ Lower u i x y := by
  simp only [reduced,Bool.and_eq_true,guard,List.all_eq_true,decide_eq_true_eq,Lower]
  rw [covers]
  simp only [sampled]
  constructor
  · exact fun h => ⟨h.1.1,h.1.2,fun l c p a => h.2 l a.1 c a.2.1 p a.2.2.1 a.2.2.2⟩
  · exact fun h => ⟨⟨h.1,h.2.1⟩,fun l f c g p j a => h.2.2 l c p ⟨f,g,j,a⟩⟩

end RCompress.Zstd.Joined.Stored.Compact.Context
