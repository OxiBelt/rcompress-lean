import RCompress.Cost.PullFrontier

namespace RCompress.Pull

def left (n : Nat) := (List.range (side n)).map fun i => (i+1,calls n (i+1))
def right (n : Nat) := (left n).map Prod.swap

def axis (n : Nat) :=
  if side n*(side n+1) < n then [(side n+1,side n+1)] else []

/-- Positive output demand. The zero-demand optimum is (0,0). -/
def generate (n : Nat) := if n = 0 then [(0,0)] else left n ++ right n ++ axis n

variable {n q b : Nat}

theorem minimum (pos : 0 < n) (ok : Pareto n q b) :
    0 < q ∧ 0 < b ∧ b = calls n q := by
  have fit : n ≤ q*b := ok.1
  have a : 0 < q := Nat.pos_of_ne_zero (by intro h;rw [h,Nat.zero_mul] at fit;omega)
  have y : 0 < b := Nat.pos_of_ne_zero (by intro h;rw [h,Nat.mul_zero] at fit;omega)
  exact ⟨a,y,(ok.2 q (calls n q) ((calls_iff pos a).mp (Nat.le_refl _))
    (Nat.le_refl _) ((calls_iff pos a).mpr fit)).2.symm⟩

theorem lhs (pos : 0 < n) : (q,b) ∈ left n ↔ Pareto n q b ∧ q ≤ side n := by
  constructor
  · intro mem
    obtain ⟨i,hi,e⟩ := List.mem_map.mp mem
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    have small := List.mem_range.mp hi
    exact ⟨corner pos (Nat.succ_pos _) small,small⟩
  · rintro ⟨best,small⟩
    obtain ⟨yes,_,rfl⟩ := minimum pos best
    exact List.mem_map.mpr ⟨q-1,List.mem_range.mpr (by omega),by rw [Nat.sub_add_cancel yes]⟩

theorem rhs (pos : 0 < n) : (q,b) ∈ right n ↔ Pareto n q b ∧ b ≤ side n := by
  have swap : (q,b) ∈ right n ↔ (b,q) ∈ left n := by
    constructor
    · intro hit
      obtain ⟨⟨x,y⟩,mem,h⟩ := List.mem_map.mp hit
      have eq : (x,y) = (b,q) := congrArg Prod.swap h
      exact eq ▸ mem
    · intro hit;exact List.mem_map.mpr ⟨_,hit,rfl⟩
  rw [swap,lhs pos,symmetry]

theorem center (pos : 0 < n) :
    (q,b) ∈ axis n ↔ Pareto n q b ∧ side n < q ∧ side n < b := by
  have room := (region pos).2
  constructor
  · intro mem
    rw [axis] at mem
    split at mem
    next low =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
      refine ⟨exact room ?_ ?_,Nat.lt_succ_self _,Nat.lt_succ_self _⟩
      · rwa [Nat.add_sub_cancel,Nat.mul_comm]
      · rwa [Nat.add_sub_cancel]
    next => contradiction
  · rintro ⟨ok,big,high⟩
    obtain ⟨rfl,rfl⟩ := ok.2 _ _ room big high
    have := (lower ok (by omega) (by omega)).2
    rw [Nat.add_sub_cancel] at this
    simp [axis,this]

theorem generated : (q,b) ∈ generate n ↔ Pareto n q b := by
  cases n with
  | zero =>
    constructor
    · intro hit
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hit)
      exact ⟨Nat.zero_le _,fun x y _ a b => by omega⟩
    · intro h
      obtain ⟨rfl,rfl⟩ := h.2 0 0 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      exact List.mem_cons_self ..
  | succ n =>
    have pos := Nat.succ_pos n
    rw [generate,ite_eq_right (by omega),List.mem_append,List.mem_append,lhs pos,rhs pos,center pos]
    grind

theorem count (pos : 0 < n) :
    (generate n).length = 2*side n + if side n*(side n+1) < n then 1 else 0 := by
  simp [generate,Nat.ne_of_gt pos,right,left,axis]
  split <;> simp <;> omega

theorem distinct (n : Nat) : (generate n).Nodup := by
  by_cases eq : n = 0
  · simp [generate,eq]
  have pos := Nat.pos_of_ne_zero eq
  have a : (left n).Nodup := by
    rw [left,List.Nodup,List.pairwise_map]
    exact List.nodup_range.imp (fun ne e => ne (Nat.succ.inj (Prod.mk.inj e).1))
  have b : (right n).Nodup := by
    rw [right,List.Nodup,List.pairwise_map]
    exact a.imp (fun ne e => ne (by simpa using congrArg Prod.swap e))
  have c : (axis n).Nodup := by unfold axis;split <;> simp
  rw [generate,ite_eq_right eq,List.Nodup,List.pairwise_append,List.pairwise_append]
  refine ⟨⟨a,b,?_⟩,c,?_⟩
  · rintro ⟨x,y⟩ u _ v rfl
    obtain ⟨ok,xle⟩ := (lhs pos).mp u
    exact (Nat.not_le_of_gt (upper pos xle ok.1)) ((rhs pos).mp v).2
  · rintro ⟨x,y⟩ u _ v rfl
    obtain ⟨_,xgt,ygt⟩ := (center pos).mp v
    rcases List.mem_append.mp u with first | second
    · exact Nat.not_le_of_gt xgt ((lhs pos).mp first).2
    · exact Nat.not_le_of_gt ygt ((rhs pos).mp second).2

def selected (n q b : Nat) :=
  if n = 0 then q == 0 && b == 0 else q == calls n b && b == calls n q

theorem criterion : selected n q b ↔ Pareto n q b := by
  by_cases zero : n = 0
  · subst n;rw [← generated];simp [selected,generate]
  have pos := Nat.pos_of_ne_zero zero
  simp only [selected,zero,↓reduceIte,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨lo,hi⟩
    have yes : 0 < q := by rw [lo];exact Nat.succ_pos _
    have high : 0 < b := by rw [hi];exact Nat.succ_pos _
    apply exact ((calls_iff pos yes).mp (Nat.le_of_eq hi.symm))
    · apply Nat.lt_of_not_ge;intro bad
      have le := (calls_iff pos yes).mpr bad
      omega
    · rw [Nat.mul_comm];apply Nat.lt_of_not_ge;intro bad
      have le := (calls_iff pos high).mpr bad
      omega
  · intro ok
    exact ⟨(minimum pos (symmetry.mp ok)).2.2,(minimum pos ok).2.2⟩

theorem uniformPicks (n q : Nat) (pos : 0 < n) (yes : 0 < q) :
    let b := calls n q
    let best := calls n b
    best ≤ q ∧ Pareto n best b := by
  let b := calls n q
  have high : 0 < b := Nat.succ_pos _
  have covered : Fits n q b := (calls_iff pos yes).mp (Nat.le_refl _)
  have le : calls n b ≤ q := (calls_iff pos high).mpr (by rwa [Fits,Nat.mul_comm])
  have first : 0 < calls n b := Nat.succ_pos _
  have pass : Fits n b (calls n b) := (calls_iff pos high).mp (Nat.le_refl _)
  have small : calls n (calls n b) ≤ b := (calls_iff pos first).mpr (by rwa [Fits,Nat.mul_comm])
  have opposite : b ≤ calls n (calls n b) := by
    apply (calls_iff pos yes).mpr
    exact Nat.le_trans ((calls_iff pos first).mp (Nat.le_refl _)) (Nat.mul_le_mul_right _ le)
  exact ⟨le,criterion.mp (by simp [selected,Nat.ne_of_gt pos];exact Nat.le_antisymm opposite small)⟩

end RCompress.Pull
