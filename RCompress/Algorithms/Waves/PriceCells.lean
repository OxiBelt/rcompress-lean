import RCompress.Algorithms.Waves.NormalizedPrices

namespace RCompress.LZ.Wave.Local.Roll

/-- No absolute price or stream index. Emit a nonnegative increment.
    The caller can accumulate a total of its preferred width. -/
structure Register (w : Nat) where
  cache : Recent (BitVec w)
  current : BitVec w
  deriving Repr

namespace Register

variable {w : Nat}

def begin (w cap : Nat) : Register w :=
  ⟨(Recent.init cap 0).push 0,0⟩

def offers (q : Register w) (f : Fee) (ages : Ages) :=
  ages.filterMap (adjusted f q.current (q.cache.read 0))

def delta (q : Register w) (f : Fee) (ages : Ages) := (q.offers f ages).min?.getD 0

def issue (q : Register w) (change : Nat) : Register w :=
  let next := q.current + BitVec.ofNat w change
  ⟨q.cache.push next,next⟩

def Holds (menu : List Mode) (f : Fee) (xs : List Op) (t : Nat) (q : Register w) :=
  q.cache.Holds (widest menu) (t+1) (fun i => BitVec.ofNat w (price menu f xs (i-1))) ∧
    q.current = BitVec.ofNat w (price menu f xs t)

theorem init (w : Nat) (menu : List Mode) (f : Fee) (xs : List Op) :
    Holds menu f xs 0 (begin w (widest menu)) :=
  ⟨Recent.append (F := fun i => BitVec.ofNat w (price menu f xs (i-1))) (Recent.empty ..),rfl⟩

theorem equal {α β : Type} {xs : List α} {a b : α → Option β}
    (h : ∀ x ∈ xs, a x = b x) : xs.filterMap a = xs.filterMap b := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp h
    rw [List.filterMap_cons,List.filterMap_cons,first,ih rest]

theorem basePrice {a b : Nat} {xs : List Nat}
    (eq : (xs.map (a+·)).min? = some b) :
    xs.min? = some (b-a) ∧ a ≤ b := by
  obtain ⟨mem,bound⟩ := List.min?_eq_some_iff.mp eq
  obtain ⟨y,hit,rfl⟩ := List.mem_map.mp mem
  rw [Nat.add_sub_cancel_left,List.min?_eq_some_iff]
  exact ⟨⟨hit,fun z hz => Nat.le_of_add_le_add_left
    (bound _ (List.mem_map.mpr ⟨z,hz,rfl⟩))⟩,Nat.le_add_right ..⟩

variable {xs : List Op} {menu : List Mode} {f : Fee} {t : Nat} {h v : Bytes}
    {q : Register w}

theorem shifted (run : execute h xs = some v) (live : supported menu)
    (fit : t+1 ≤ xs.length) (width : small menu f w) (prior : Holds menu f xs t q) :
    (q.offers f (windows menu xs (t+1))).map (price menu f xs t+·) =
      quotes f (fun i => value menu f xs (t+1-i)) (windows menu xs (t+1)) := by
  rw [offers,List.map_filterMap,quotes,prior.2]
  apply equal
  intro a mem
  apply offset run live fit width (q.cache.read 0) a mem
  intro pos
  obtain ⟨m,yes,rfl⟩ := List.mem_map.mp mem
  have ⟨time,narrow⟩ := fits xs m (t+1)
  have space := Nat.le_trans narrow (contains menu m yes).1
  change reach xs m (t+1) ≠ 0 at pos
  rw [prior.1.fetch _ (Nat.pos_of_ne_zero pos) space time]
  simp only
  rw [show t+1+1-reach xs m (t+1)-1 = t+1-reach xs m (t+1) by omega]

end Register
end RCompress.LZ.Wave.Local.Roll

namespace RCompress.LZ.Wave.Local.Roll.Register

variable {xs : List Op} {menu : List Mode} {f : Fee} {t w : Nat} {h v : Bytes}
    {q : Register w}

theorem bounded (width : small menu f w) (q : Register w) (xs : List Op) (e : Nat) :
    q.delta f (windows menu xs e) < 2^w := by
  rw [delta]
  cases found : (q.offers f (windows menu xs e)).min? with
  | none => exact Nat.pow_pos (by decide)
  | some n =>
    obtain ⟨a,mem,issued⟩ := List.mem_filterMap.mp (List.min?_mem found)
    obtain ⟨m,yes,rfl⟩ := List.mem_map.mp mem
    rw [adjusted] at issued
    split at issued
    · contradiction
    next pos =>
      have le := (fits xs m e).2
      change reach xs m e ≠ 0 at pos
      cases issued
      exact Nat.lt_of_le_of_lt (Nat.sub_le ..) (width m yes (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero pos) le))

theorem update (run : execute h xs = some v) (live : supported menu)
    (fit : t+1 ≤ xs.length) (width : small menu f w) (prior : Holds menu f xs t q) :
    let x := q.delta f (windows menu xs (t+1))
    Holds menu f xs (t+1) (q.issue x) ∧ price menu f xs t+x = price menu f xs (t+1) := by
  have eq := valid run live f fit
  rw [successor,bestPrice,← shifted run live fit width prior] at eq
  obtain ⟨deltaValue,le⟩ := basePrice eq
  simp only [delta,deltaValue,Option.getD_some]
  have write := carry (w := w) le
  refine ⟨?_,Nat.add_sub_of_le le⟩
  rw [Holds,issue]
  simp only [prior.2,write]
  exact ⟨Recent.append prior.1,trivial⟩

def sumStep (f : Fee) (s : Register w × Nat) (ages : Ages) : Register w × Nat :=
  let change := s.1.delta f ages
  (s.1.issue change,s.2+change)

def run (w : Nat) (menu : List Mode) (f : Fee) (xs : List Op) :=
  let cap := widest menu
  paired cap (depth cap) menu (begin w cap,0) (sumStep f) xs

theorem prefixState (valid : execute h xs = some v) (live : supported menu)
    (width : small menu f w) (fit : t ≤ xs.length) :
    let s := run w menu f (xs.take t)
    Matches menu xs t s.1 ∧ Holds menu f xs t s.2.1 ∧ s.2.2 = price menu f xs t := by
  induction t with
  | zero => exact ⟨initialState ..,init ..,rfl⟩
  | succ t ih =>
    obtain ⟨old,prior,last⟩ := ih (Nat.le_of_succ_le fit)
    have here := progress valid (contains menu) old
      (List.getElem?_eq_getElem (show t < xs.length from fit))
    rw [List.take_succ_eq_append_getElem (show t < xs.length from fit),run,paired,
      List.foldl_append,List.foldl_cons,List.foldl_nil]
    let q := run w menu f (xs.take t)
    change _ ∧ Holds _ _ _ _ (sumStep f q.2 (step q.1 xs[t]).sizes).1 ∧
      (sumStep f q.2 (step q.1 xs[t]).sizes).2 = _
    have atT : (step q.1 xs[t]).sizes = windows menu xs (t+1) := here.reaches
    rw [atT]
    have ⟨next,ok⟩ := update valid live fit width prior
    refine ⟨?_,next,?_⟩
    · exact progress valid (contains menu) old (List.getElem?_eq_getElem fit)
    · change q.2.2 = _ at last
      rw [sumStep]
      dsimp only
      rw [last];exact ok

end RCompress.LZ.Wave.Local.Roll.Register

namespace RCompress.LZ.Wave.Local.Roll.Register

def largest (f : Fee) : List Mode → Nat
  | [] => 0
  | m::ms => if 0 < m.width then max (f m) (largest f ms) else largest f ms

def bits (f : Fee) (menu : List Mode) :=
  let n := largest f menu
  if n = 0 then 0 else n.log2+1

theorem covers (menu : List Mode) (f : Fee) (w : Nat) :
    small menu f w ↔ largest f menu < 2^w := by
  unfold small
  induction menu with
  | nil => simp [largest,Nat.pow_pos]
  | cons m ms ih =>
    rw [List.forall_mem_cons,ih,largest]
    split
    next yes => simp [yes,Nat.max_lt]
    next no => simp [no]

theorem selected (menu : List Mode) (f : Fee) (w : Nat) :
    bits f menu ≤ w ↔ small menu f w := by
  rw [covers,bits]
  by_cases z : largest f menu = 0
  · simp [z,Nat.pow_pos]
  · simp only [z,↓reduceIte]
    exact Nat.log2_lt z

def estimate (menu : List Mode) (f : Fee) (xs : List Op) :=
  if xs.isEmpty || menu.any (fun m => decide (0 < m.width)) then
    some (run (bits f menu) menu f xs).2.2
  else none

theorem exact {xs : List Op} {h v : Bytes}
    (valid : execute h xs = some v) (menu : List Mode) (f : Fee) :
    estimate menu f xs = (DP.solve menu f xs).map DP.Path.cost := by
  by_cases live : supported menu
  · have yes : menu.any (fun m => decide (0 < m.width)) = true := by
      simpa only [Ne,supported,List.any_eq_true,decide_eq_true_eq] using live
    have size := (selected menu f _).mp (Nat.le_refl _)
    have ready := prefixState valid live size (Nat.le_refl _)
    rw [List.take_length] at ready
    have price := Roll.valid valid live f (Nat.le_refl _)
    rw [estimate,yes,Bool.or_true,ite_eq_left rfl,ready.2.2]
    exact price.symm
  · have no : menu.any (fun m => decide (0 < m.width)) = false := by
      apply Bool.eq_false_iff.mpr
      simpa only [Ne,supported,List.any_eq_true,decide_eq_true_eq] using live
    cases xs with
    | nil => rfl
    | cons x xs =>
      have impossible : DP.solve menu f (x::xs) = none := by
        apply DP.impossible.mpr
        intro ts plan
        generalize e : x::xs = all at plan
        cases plan with
        | nil => contradiction
        | @issue a b m rest mem possible _ =>
          exact live ⟨_,mem,Nat.lt_of_lt_of_le possible.1 possible.2.1⟩
      rw [estimate,no,impossible];rfl

end RCompress.LZ.Wave.Local.Roll.Register
