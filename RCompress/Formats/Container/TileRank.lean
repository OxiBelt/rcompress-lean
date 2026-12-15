import RCompress.Formats.Container.TileMinimum

namespace RCompress.Container.Tiles

structure Snapshot where
  counts : Window
  size : Nat
  id : Nat
  deriving BEq, Repr, DecidableEq

namespace Snapshot

def start : Snapshot := ⟨base,0,0⟩

def push (q : Snapshot) : Tile → Snapshot
  | none => ⟨q.counts.step,q.size+1,q.id⟩
  | some hidden =>
    ⟨q.counts.step.step.step.step,q.size+4,
      q.counts.three+hidden.toNat*q.counts.here+q.id⟩

def save (xs : Word) := xs.foldl push start

def ideal (xs : Word) := Snapshot.mk (state (span xs)) (span xs) (rank xs)

theorem step (xs : Word) (t : Tile) : push (ideal xs) t = ideal (t::xs) := by
  cases t <;> rfl

theorem extend (xs ys : Word) :
    xs.foldl push (ideal ys) = ideal (xs.reverse ++ ys) := by
  induction xs generalizing ys with
  | nil => rfl
  | cons t xs ih =>
    rw [List.foldl_cons,step,ih,List.reverse_cons,List.append_assoc,List.singleton_append]

theorem reverse (xs : Word) : save xs = ideal xs.reverse := by
  have h := extend xs []
  rw [List.append_nil] at h
  exact h

end Snapshot
end RCompress.Container.Tiles

namespace RCompress.Container.Tiles

theorem span_append (xs ys : Word) : span (xs++ys) = span xs + span ys := by
  induction xs with
  | nil => simp [span]
  | cons t xs ih =>
    cases t <;> rw [List.cons_append,span,span,ih] <;> omega

theorem span_reverse (xs : Word) : span xs.reverse = span xs := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    rw [List.reverse_cons,span_append,ih]
    cases t <;> rfl

namespace Snapshot

def thaw (n i : Nat) := Snapshot.mk (roll base n) n i

def restore (n i : Nat) : Option Word :=
  if i < (roll base n).here then some (Tiles.decode n i).reverse else none

theorem count_eq (n : Nat) : roll base n = state n := by
  have h := roll_eq 0 n
  rw [Nat.zero_add] at h
  exact h

theorem saved (xs : Word) :
    (save xs).size = span xs ∧ (save xs).id < count (span xs) ∧
      thaw (span xs) (save xs).id = save xs := by
  rw [reverse,← span_reverse xs]
  exact ⟨rfl,range _,by rw [thaw,count_eq];rfl⟩

theorem resume (xs ys : Word) :
    ys.foldl push (thaw (span xs) (save xs).id) = save (xs++ys) := by
  rw [(saved xs).2.2,save,save,List.foldl_append]

theorem inverse (xs : Word) : restore (span xs) (save xs).id = some xs := by
  have lt := (saved xs).2.1
  unfold count at lt
  rw [restore,count_eq,ite_eq_left lt,reverse,← span_reverse xs]
  change some (Tiles.decode (span xs.reverse) (rank xs.reverse)).reverse = _
  rw [Tiles.restore,List.reverse_reverse]

theorem onto {n i : Nat} (fits : i < count n) :
    ∃ xs, restore n i = some xs ∧ span xs = n ∧ (save xs).id = i := by
  have h := Tiles.unrank fits
  refine ⟨(Tiles.decode n i).reverse,?_,by rw [span_reverse,h.1],?_⟩
  · unfold count at fits
    rw [restore,count_eq,ite_eq_left fits]
  · rw [reverse,List.reverse_reverse];exact h.2

end Snapshot
end RCompress.Container.Tiles

namespace RCompress.Container.Tiles

def Window.back (v : Window) : Window :=
  ⟨(v.three-v.two)/2,v.here,v.one,v.two⟩

theorem rewind (n : Nat) : (state (n+1)).back = state n := by
  rw [state,Window.back,Window.step]
  simp

namespace Snapshot

def peel : Nat → Window → Nat → Word → Word
  | 0, _, _, out => out
  | 1, _, _, out => none::out
  | 2, _, _, out => none::none::out
  | 3, _, _, out => none::none::none::out
  | n+4, s, i, out =>
    let a := s.back
    if i < a.here then peel (n+3) a i (none::out)
    else
      let b := a.back.back.back
      let j := i-a.here
      if j < b.here then peel n b j (some false::out)
      else peel n b (j-b.here) (some true::out)

theorem peel_eq (n i : Nat) (out : Word) :
    peel n (state n) i out = (Tiles.decode n i).reverse ++ out := by
  induction n using words.induct generalizing i out with
  | case1 | case2 | case3 | case4 => rfl
  | case5 n left right =>
    rw [peel,Tiles.decode]
    simp only [rewind,show ∀ i, (state i).here = count i from fun _ => rfl]
    by_cases h : i < count (n+3)
    · simp [h,left,List.append_assoc]
    · have e : i-count (n+3) < count n ↔ i < count (n+3) + count n := by omega
      by_cases k : i < count (n+3)+count n <;>
        simp [h,e,k,right,List.append_assoc]

end Snapshot
end RCompress.Container.Tiles

namespace RCompress.Container.Tiles.Snapshot

def load (n i : Nat) : Option Word :=
  let s := roll base n
  if i < s.here then some (peel n s i []) else none

theorem reads (n i : Nat) : load n i = restore n i := by
  simp [load,restore,count_eq,peel_eq]

theorem direct (xs : Word) : load (span xs) (save xs).id = some xs := by
  rw [reads,inverse]

theorem rejects {n i : Nat} : load n i = none ↔ count n ≤ i := by
  simp [load,count_eq,count]

end RCompress.Container.Tiles.Snapshot
