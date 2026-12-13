import RCompress.Formats.Brotli.Staged.Policy
import RCompress.Formats.Brotli.Staged.FineMethod

namespace RCompress.Brotli.Staged.Choices
open Wire Script

def atom (flag : Bool) (n : Nat) :=
  if flag then ask .book (prefixCode n) else Fine.tree n

def entry (flag : Bool) (c : Code) (m : Nat) :=
  if flag then ask .run (mapRun c m) else Fine.readRun c m

def method (q : Choices) : Method where
  switching := if q.switch then ask .category category else Fine.categoryReader
  modes := fun n => if q.modes then ask .modes (Grammar.fields 2 n) else Fine.vector 2 n
  contexts := mapWith (atom q.mapTree) (entry q.run)
  books := fun n k => repeated (atom (if n = 256 then q.literal else q.command) n) [] k
  distances := if q.distance then bookset else Fine.fields.distances

variable {w n t : Nat} {large : Bool} {q : Choices} {flag : Bool}

theorem treeFit (room : 24 ≤ w) (fit : flag → Limit.allowance n ≤ w)
    (valid : 1 ≤ n) (small : n ≤ 2048) :
    Models w (if flag then 1 else n+19) (atom flag n) (prefixCode n) := by
  rw [atom];split
  next yes => exact (atomic valid small).widen (fit yes)
  next => exact (Fine.tree_ok small).widen room

theorem runFit (room : 24 ≤ w) (fit : flag → 31 ≤ w) (c : Code) (r : Nat)
    (short : Limit.Short c 15) (maxRun : r ≤ 16) :
    Models w (if flag then 1 else 2) (entry flag c r) (mapRun c r) := by
  rw [entry];split
  next yes => exact (runAtomBound short maxRun).widen (fit yes)
  next => exact (Fine.readRun_ok short maxRun).widen room

theorem mapFit (fit : q.Fits large w) (lo : 1 ≤ t) (hi : t ≤ 256) :
    Models w (mapCost q n) (q.method.contexts n t) (contextMap n t) := by
  obtain ⟨room,_,_,cap,price,_⟩ := fit
  apply mapWith_ok (by omega) _ (runFit room price) lo hi
  intro i pos small
  have bound : q.mapTree → Limit.allowance i ≤ w := by
    intro yes;have := cap yes;unfold Limit.allowance;omega
  apply (treeFit room bound pos (by omega)).weaken
  split <;> omega

theorem mapMore {m : Nat} (q : Choices) (le : n ≤ m) :
    mapCost q n ≤ mapCost q m := by
  unfold mapCost
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ le) _) _) _

theorem support (fit : q.Fits large w) : Works q.method large w q.bill := by
  have room := fit.1
  obtain ⟨_,sw,ms,_,_,lit,cmd,dist⟩ := id fit
  refine ⟨?_,fun _ hi => (Fine.one (Nat.le_trans hi (by decide))).widen room,
    fewBound.widen (by omega),?_,?_,?_,?_,?_,?_⟩
  · simp only [method,bill];split
    next yes => exact catBound.widen (sw yes)
    next => exact Fine.category_ok.widen room
  · intro n hi
    simp only [method,bill];split
    next yes => exact (modesBound hi).widen (ms yes)
    next => exact ((Fine.vector_ok (by decide : 2 ≤ Fine.width)).weaken hi).widen room
  · intro n t le lo hi;exact (mapFit fit lo hi).weaken (mapMore q le)
  · intro n t le lo hi;exact (mapFit fit lo hi).weaken (mapMore q le)
  · intro m le
    have ok := treeFit room (n := 256) lit (by decide) (by decide)
    apply (ok.many m).weaken
    simp only [bill];split <;> omega
  · intro m le
    have ok := treeFit room (n := 704) cmd (by decide) (by decide)
    apply (ok.many m).weaken
    simp only [bill];split <;> omega
  · intro p physical pos cap alphabet m size
    simp only [bill,method];split
    next yes =>
      have all := ((distancesBound physical (by omega) cap alphabet).widen (dist yes)).many m
      rw [Nat.one_mul] at all
      exact (all.congr (distribute _ _ _)).weaken size
    next => exact ((Fine.supported large).dist _ physical pos cap alphabet m size).widen room

end RCompress.Brotli.Staged.Choices
