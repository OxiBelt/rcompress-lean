import RCompress.Algorithms.Waves.RebaseFamily

namespace RCompress.LZ.Wave.Rebase
open Wave.Chain

theorem independent {i cap : Nat} {t : Token} {xs : List Op} (word : Word cap t xs)
    (left right raw sub : List Op) (same : left.length = right.length)
    (atI : i < t.size) :
    let j := left.length+i+1
    ∃ q, q ≤ Shortcut.skip cap i t ∧ parent (right++(xs++sub)) j =
      ancestor (left++(Wave.spell t++raw)) (q+1) j := by
  dsimp only
  cases t with
  | lit b =>
    have eq : xs = [.byte b] := word
    have z : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ atI)
    subst i;subst xs
    have zero (p tail : List Op) :
        parent (p++([.byte b]++tail)) (p.length+1) = 0 := by
      rw [parent,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self];rfl
    refine ⟨0,Nat.le_refl _,?_⟩
    change parent _ (left.length+1) = parent (left++([.byte b]++raw)) (left.length+1)
    rw [zero,same,zero]
  | copy d n =>
    change i < n at atI
    have yes := List.getElem?_eq_getElem (l := xs) (i := i) (by rw [word.2.2.1];exact atI)
    obtain ⟨q,inside,space,eq⟩ := word.2.2.2 _ _ yes
    refine ⟨q,Shortcut.greatest word.1 inside (Nat.le_trans space (Nat.le_max_left ..)),?_⟩
    rw [Wave.spell,Shortcut.chain _ _ _ atI inside,parent,List.getElem?_append_right (by omega),
      show left.length+i-right.length = i by omega,List.getElem?_append_left
        (by rw [word.2.2.1];exact atI),yes,eq]

end RCompress.LZ.Wave.Rebase


namespace RCompress.LZ.Wave.Rebase
open Chain

variable {cap : Nat} {ts : List Token} {t : Token} {xs ys zs : List Op}

theorem Program.factor {a b : List Token} (ok : Program cap (a++t::b) ys) :
    ∃ p w q, ys = p++(w++q) ∧ p.length = (Wave.program a).length ∧ Word cap t w := by
  induction a generalizing ys with
  | nil =>
    cases ok with
    | @cons _ _ x y word _ => exact ⟨[],x,y,rfl,rfl,word⟩
  | cons h a ih =>
    cases ok with
    | @cons _ _ x y word rest =>
      obtain ⟨u,w,q,rfl,same,live⟩ := ih rest
      refine ⟨x++u,w,q,(List.append_assoc ..).symm,?_,live⟩
      rw [List.length_append,same,word.length]
      change _ = (Wave.spell h++Wave.program a).length
      rw [List.length_append,spell_size]

theorem Program.ahead (ok : Program cap ts ys) :
    Ahead (Wave.program ts) ys (Shortcut.program cap ts) := by
  intro j le
  by_cases zero : j = 0
  · subst j;exact reflexive _ 0
  obtain ⟨a,t,b,i,rfl,rfl,inside⟩ := Shortcut.cell (by omega : 0 < j) le
  obtain ⟨p,w,q,rfl,same,live⟩ := ok.factor
  obtain ⟨k,low,eq⟩ :=
    independent live (Wave.program a) p (Wave.program b) q same.symm inside
  rw [Shortcut.placed _ _ _ _ inside,eq]
  simp only [Wave.program,List.flatMap_append,List.flatMap_cons]
  exact Chain.farther _ (Nat.succ_le_succ low) _

/-- Ordering on the maximal program suffices. The rival need not
    preserve the order of two neighbouring nodes along a chain. -/
theorem compare (order : Ordered xs zs) (rel : Ahead xs ys zs)
    {i : Nat} (fit : i ≤ xs.length) (n : Nat) :
    Before xs (ancestor zs n i) (ancestor ys n i) := by
  induction n with
  | zero => exact reflexive ..
  | succ n ih =>
    have le := Nat.le_trans (within ys n i) fit
    exact (order.ancestor ih le).trans (rel _ le)

theorem Program.limit (ok : Program cap ts ys) {e : Nat} (fit : e ≤ ys.length) (m : Mode) :
    earliest (Shortcut.program cap ts) m e ≤ earliest ys m e := by
  rw [ok.length] at fit
  have eq : high (Shortcut.program cap ts) (2^m.stages) e ≤ high ys (2^m.stages) e := by
    refine high_iff.mpr ?_
    intro i le
    exact Nat.le_trans (compare (Shortcut.order cap ts) ok.ahead (Nat.le_trans le fit) _).le
      ((high_iff.mp (Nat.le_refl _)) _ le)
  rw [earliest,earliest];omega

end RCompress.LZ.Wave.Rebase

namespace RCompress.LZ.Wave.Rebase

variable {cap : Nat} {ts : List Token} {ys : List Op} {menu : List Mode} {tasks : List Task}
    {p : Limits} {h out : Bytes}

theorem Program.transport (ok : Program cap ts ys) {e : Nat} (fit : e ≤ ys.length)
    (live : Schedule menu (ys.take e) tasks) :
    Schedule menu ((Shortcut.program cap ts).take e) tasks := by
  induction e using Nat.strongRecOn generalizing tasks with
  | ind e ih =>
    by_cases empty : e = 0
    · subst e;simpa using live
    obtain ⟨i,m,_,yes,le,lt,head,rfl⟩ := lastAt live (by omega) fit
    have good := ih i lt (by omega) head
    exact finishAt good yes (by rw [Shortcut.length,← ok.length];exact fit)
      (Nat.le_trans (ok.limit fit m) le) lt

theorem Program.keeps (ok : Program cap ts ys) (live : Schedule menu ys tasks) :
    Schedule menu (Shortcut.program cap ts) tasks := by
  have h := ok.transport (e := ys.length) (tasks := tasks) (menu := menu) (Nat.le_refl _)
    (by rw [List.take_length];exact live)
  rwa [ok.length,← Shortcut.length cap ts,List.take_length] at h

theorem Program.replay (ok : Program cap ts ys) (valid : Expands p h ts out)
    (live : Schedule menu ys tasks) :
    perform menu h ys tasks = some out ∧ perform menu h (Shortcut.program cap ts) tasks = some out :=
  ⟨live.execute (ok.read valid),(ok.keeps live).execute (Shortcut.accurate cap valid)⟩

theorem union (valid : Expands p h ts out) :
    (∃ ys, Program cap ts ys ∧ Schedule menu ys tasks) ↔
    required ts ≤ cap ∧ Schedule menu (Shortcut.program cap ts) tasks :=
  ⟨fun ⟨_,ok,live⟩ => ⟨ok.required_le,ok.keeps live⟩,
   fun ⟨le,live⟩ => ⟨_,maximal valid le,live⟩⟩

variable {α : Type} (g : Metric α)

def Attainable (cap : Nat) (ts : List Token) (menu : List Mode) (price : α) :=
  ∃ ys, Program cap ts ys ∧ g.Attained menu ys price

theorem attainable (valid : Expands p h ts out) (enough : required ts ≤ cap) (x : α) :
    Attainable g cap ts menu x ↔ g.Attained menu (Shortcut.program cap ts) x :=
  ⟨fun ⟨_,ok,_,live,cost⟩ => ⟨_,ok.keeps live,cost⟩,fun hit => ⟨_,maximal valid enough,hit⟩⟩

theorem optimal (valid : Expands p h ts out) (enough : required ts ≤ cap) (x : α) :
    x ∈ (g.solve menu (Shortcut.program cap ts)).map Label.price ↔
    Attainable g cap ts menu x ∧ ∀ y, Attainable g cap ts menu y → g.le y x → y = x := by
  simp only [g.optimal,Metric.Efficient,attainable g valid enough]

end RCompress.LZ.Wave.Rebase
