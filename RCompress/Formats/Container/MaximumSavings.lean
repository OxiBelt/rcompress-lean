import RCompress.Formats.Container.WitnessArchive

namespace RCompress.Container.Stream.Pressure.Fill

def suffix (n : Nat) : List Located :=
  [⟨pos n,index n⟩,⟨pos n+(9+n),last n⟩]

def weight (n : Nat) := 4*(later n+1)

theorem closing (p : Profile) {n : Nat} (lo : 8 ≤ n) (hi : n < 2^63)
    (c : ProfileOrder.Code true) (t : Tail) (rev : List Entry)
    (same : rev.reverse = (value n).entries) (vol : Debt.bytes rev = weight n) :
    bill .stream p (.extended c t (.prior rev)) (suffix n) = weight n := by
  have strip : removeFront rev.reverse (value n).entries = some [] :=
    removeFront_iff.mpr (by rw [same,List.append_nil])
  have step : Debt.step (.prior rev) ⟨pos n,index n⟩ = .due (pos n) (value n).repeated [] := by
    change Debt.reconcile (pos n) (value n).repeated
      (removeFront rev.reverse (value n).entries) = _
    rw [strip];rfl
  have work : Reader.stream.pay (last n) ≤ weight n := by
    change (last n).payloadSize-1 ≤ 4*(later n+1)
    have := (limit lo hi).2;omega
  have empty : (Debt.due (pos n) (value n).repeated []).volume = 0 := rfl
  have still : Debt.step (.due (pos n) (value n).repeated []) ⟨pos n+(9+n),last n⟩ =
      .due (pos n) (value n).repeated [] := rfl
  have drop : Reader.stream.pay (index n) = 0 := rfl
  simp only [suffix,bill,LayoutState.pending,LayoutState.step,step,still,empty,drop,
    show (Debt.prior rev).volume = weight n from vol]
  omega

theorem growing (p : Profile) {n : Nat} (lo : 8 ≤ n) (hi : n < 2^63)
    (i m : Nat) (c : ProfileOrder.Code true) (t : Tail) (rev : List Entry)
    (same : rev.reverse ++ records i m = (value n).entries)
    (sum : Debt.bytes rev + 4*m = weight n) :
    let z := LayoutState.extended c t (.prior rev)
    bill .stream p z (locate i (rows m)++suffix n) = weight n ∧
    Visit p z (locate i (rows m)++suffix n) (weight n) (index n) := by
  induction m generalizing i c t rev with
  | zero =>
    rw [records,List.append_nil] at same
    have vol : Debt.bytes rev = weight n := by omega
    exact ⟨closing p lo hi c t rev same vol,by
      rw [← vol];exact .first _ _ _⟩
  | succ m ih =>
    let row := Entry.mk i head
    have next : (row::rev).reverse ++ records (i+4) m = (value n).entries := by
      rw [List.reverse_cons,List.append_assoc,List.singleton_append];exact same
    have count : Debt.bytes (row::rev) + 4*m = weight n := by
      have eq : Debt.bytes (row::rev) = 4+Debt.bytes rev := rfl
      omega
    let a := Located.mk i unit
    obtain ⟨cost,hit⟩ := ih (i+4) (ProfileOrder.locateStep true c a)
      (Tail.step p t a) (row::rev) next count
    dsimp only at cost hit ⊢
    rw [show rows (m+1) = unit::rows m from List.replicate_succ,locate,List.cons_append]
    refine ⟨?_,.later hit⟩
    rw [bill]
    change max (Debt.bytes rev+2) _ = _
    exact (Nat.max_eq_right (Nat.le_trans (by omega : Debt.bytes rev+2 ≤ weight n)
      (Nat.le_of_eq cost.symm))).trans cost

end RCompress.Container.Stream.Pressure.Fill

namespace RCompress.Container.Stream.Pressure.Fill

variable {n : Nat} (lo : 8 ≤ n) (hi : n < 2^63)
include lo hi

theorem costs (p : Profile) :
    frameBill .stream p (frame p.convention n) = weight n ∧
    frameBill .fixed p (frame p.convention n) = weight n+(n-1) ∧
    frameBill .pocket p (frame p.convention n) = weight n+(n-1)+9 := by
  obtain ⟨cost,hit⟩ := growing p lo hi 5 (later n+1) (ProfileOrder.initial true)
    Tail.start [] rfl (by change 0+4*(later n+1) = _;rw [Nat.zero_add];rfl)
  have le : n ≤ full := by unfold full;omega
  have bound := Pressure.frame (file p.convention lo hi) (admitted _ lo hi) p
  rw [Nat.min_eq_left le] at bound
  have eq (r : Reader) :
      frameBill r p (frame p.convention n) =
      bill r p (.extended (ProfileOrder.initial true) Tail.start (.prior []))
        (locate 5 (rows (later n+1))++suffix n) := by
    rw [frameBill,located,LayoutState.start,
      show (frame p.convention n).flags = p.convention.encode true from rfl,
      (p.convention.inverse true).1,ite_eq_left rfl];rfl
  have stream : frameBill .stream p (frame p.convention n) = weight n := (eq _).trans cost
  have expensive := hit.bound .pocket
  have active : Reader.pocket.pay (index n) = 9+(n-1) := by
    rw [Reader.pay,Buffered.delta,ite_eq_right (show ¬(index n).payloadSize = 0 by
      change ¬n = 0;omega),Buffered.header,ite_eq_left rfl,(dimensions n).1];rfl
  rw [active,← eq] at expensive
  unfold Scale at bound
  omega

theorem actual (p : Policy) (s : Brotli.Standard) {cap : Nat} (bound : n ≤ cap)
    {parts : List Bytes} (same : parts.flatten = wire p.profile.convention n) :
    cost p s 0 cap parts.flatten = weight n ∧
    charged false p s 0 cap parts.flatten = weight n+(n-1) ∧
    old p s 0 cap parts.flatten = weight n+(n-1)+9 := by
  obtain ⟨a,ok,_⟩ := accepted p s lo hi bound same
  obtain ⟨f,parse,_,agree⟩ := Pressure.all ok
  rw [same,Frame.parse_iff.mpr (file _ lo hi)] at parse
  cases parse
  rw [← show observed .stream p s 0 cap parts.flatten = cost p s 0 cap parts.flatten from rfl,
      ← show observed .fixed p s 0 cap parts.flatten = charged false p s 0 cap parts.flatten from rfl,
      ← show observed .pocket p s 0 cap parts.flatten = old p s 0 cap parts.flatten from rfl,
      agree,agree,agree]
  exact costs lo hi p.profile

end RCompress.Container.Stream.Pressure.Fill
