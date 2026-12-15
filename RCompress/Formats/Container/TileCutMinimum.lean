import RCompress.Formats.Container.TileCutCount

namespace RCompress.Container.Tiles.Cut
open RCompress.Container.Tiles.Packets

def fill : State → Bytes
  | .header x xs => x::xs
  | .stream _ .ready => []
  | .stream _ .tag => [2,0,0]
  | .stream _ .kind => [0,0]
  | .stream _ .flag => [0]

def resume (st : State) (tail : Bytes) := (feed st tail).bind finish

theorem append (c : Convention) (xs ys : Bytes) :
    Aggregate.encode c (xs++ys) = (consume c xs).bind (fun st => resume st ys) := by
  rw [← Packets.exact,parse,consume,List.foldlM_append,consume]
  cases h : xs.foldlM step (start c) <;> rfl

theorem gain {x y : State} {b : UInt8} (hit : step x b = some y) :
    (fill x).length ≤ (fill y).length+1 := by
  cases x with
  | header a rest =>
    rw [step] at hit
    split at hit
    · cases hit
      cases rest <;> simp [fill,enter]
    · contradiction
  | stream z p =>
    cases p with
    | ready => exact Nat.zero_le _
    | tag | kind =>
      rw [step] at hit
      split at hit
      · cases hit;simp [fill]
      · contradiction
    | flag => exact Nat.succ_le_succ (Nat.zero_le _)

theorem lower {x : State} {tail : Bytes} {v : Aggregate.Mixed} (ok : resume x tail = some v) :
    (fill x).length ≤ tail.length := by
  induction tail generalizing x with
  | nil =>
    change finish x = some v at ok
    cases x with
    | header => contradiction
    | stream z p => cases p <;> first | contradiction | exact Nat.zero_le _
  | cons b tail ih =>
    rw [resume,feed,List.foldlM_cons] at ok
    cases hit : step x b with
    | none => rw [hit] at ok;contradiction
    | some y =>
      rw [hit] at ok
      exact Nat.le_trans (gain hit) (Nat.succ_le_succ (ih (x := y) ok))

theorem available {c : Convention} {xs : Bytes} {x : State} (ok : consume c xs = some x) :
    (resume x (fill x)).isSome ∧ (fill x).length ≤ 9 := by
  have valid := sound ok
  cases x with
  | header h hs =>
    change xs++h::hs = _ at valid
    have size := congrArg List.length valid
    rw [List.length_append,equal_length,span] at size
    have live : (h::hs).foldlM step (.header h hs) = some (.stream Register.start .ready) :=
      open_header (h::hs)
    rw [fill,resume,feed,live]
    exact ⟨rfl,by omega⟩
  | stream z p =>
    obtain ⟨_,_,_,cap⟩ := valid
    cases p with
    | ready => exact ⟨rfl,by simp [fill]⟩
    | tag | kind | flag =>
      have live : z.extent+4 ≤ 103 := by simpa using cap
      have fit : Register.take z (some false) = some (Register.step z (some false)) :=
        ite_eq_left live
      simp [fill,resume,feed,step,emit,fit,finish]

end RCompress.Container.Tiles.Cut

namespace RCompress.Container.Tiles.Cut
open RCompress.Container.Tiles.Packets

variable {c : Convention} {xs ys : Bytes} {a b : State}

def separates (c : Convention) (xs ys tail : Bytes) :=
  Aggregate.encode c (xs++tail) ≠ Aggregate.encode c (ys++tail)

theorem inequality (diff : xs ≠ ys) {tail : Bytes}
    (yes : (Aggregate.encode c (xs++tail)).isSome) : separates c xs ys tail := by
  intro eq
  obtain ⟨v,hit⟩ := Option.isSome_iff_exists.mp yes
  have other := eq.symm.trans hit
  have same := (Aggregate.roundtrip hit).symm.trans (Aggregate.roundtrip other)
  exact diff (List.append_cancel_right (Option.some.inj same))

theorem live (ok : consume c xs = some a) :
    (Aggregate.encode c (xs++fill a)).isSome := by
  rw [append,ok]
  exact (available ok).1

def shortest (a b : State) := if (fill a).length ≤ (fill b).length then fill a else fill b

theorem distinguishes (left : consume c xs = some a) (right : consume c ys = some b)
    (diff : xs ≠ ys) : separates c xs ys (shortest a b) := by
  unfold shortest
  split
  · exact inequality diff (live left)
  · exact Ne.symm (inequality (Ne.symm diff) (live right))

theorem price (a b : State) :
    (shortest a b).length = min (fill a).length (fill b).length := by
  unfold shortest;split <;> omega

theorem minimum_suffix (left : consume c xs = some a) (right : consume c ys = some b)
    {tail : Bytes} (hit : separates c xs ys tail) :
    (shortest a b).length ≤ tail.length := by
  rw [price]
  rw [separates,append,append,left,right] at hit
  change resume a tail ≠ resume b tail at hit
  cases hl : resume a tail with
  | some v => exact Nat.le_trans (Nat.min_le_left ..) (lower hl)
  | none =>
    cases hr : resume b tail with
    | none => exact False.elim (hit (hl.trans hr.symm))
    | some v => exact Nat.le_trans (Nat.min_le_right ..) (lower hr)

theorem dead (no : consume c xs = none) (tail : Bytes) :
    Aggregate.encode c (xs++tail) = none := by rw [append,no];rfl

end RCompress.Container.Tiles.Cut

namespace RCompress.Container.Tiles.Cut
open RCompress.Container.Tiles.Packets

def representative (c : Convention) : Option Point → Bytes
  | none => [0]
  | some q => bytes c q

theorem zero_dead (c : Convention) : consume c [0] = none := by cases c <;> decide +kernel

def Equivalent (c : Convention) (xs ys : Bytes) :=
  ∀ tail, Aggregate.encode c (xs++tail) = Aggregate.encode c (ys++tail)

theorem distinct (c : Convention) {a b : Option Point}
    (same : Equivalent c (representative c a) (representative c b)) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b =>
      have yes := live (image c b)
      have miss := same (fill (machine c b))
      rw [representative,representative,dead (zero_dead c)] at miss
      rw [← miss] at yes
      contradiction
  | some a =>
    cases b with
    | none =>
      have yes := live (image c a)
      have miss := same (fill (machine c a))
      rw [representative,representative,dead (zero_dead c)] at miss
      rw [miss] at yes
      contradiction
    | some b =>
      have yes := live (image c a)
      have eq : bytes c a = bytes c b := by
        by_cases ok : bytes c a = bytes c b
        · exact ok
        · exact False.elim (inequality ok yes (same _))
      exact congrArg some (injective eq)

def identify (c : Convention) (xs : Bytes) :=
  (consume c xs).map (fun st => catalogue.unrank (serial st))

def run (c : Convention) (x : Option Point) (tail : Bytes) :=
  x.bind (fun q => resume (machine c q) tail)

theorem refines (c : Convention) (xs tail : Bytes) :
    run c (identify c xs) tail = Aggregate.encode c (xs++tail) := by
  rw [append,run,identify]
  cases h : consume c xs with
  | none => rfl
  | some st =>
    simp only [Option.map_some,Option.bind_some,(represents h).2]

def Enough (c : Convention) (cap : Nat) :=
  ∃ (save : Bytes → Nat) (load : Nat → Bytes → Option Aggregate.Mixed),
    (∀ xs, save xs < cap) ∧ ∀ xs tail, load (save xs) tail = Aggregate.encode c (xs++tail)

theorem minimum (c : Convention) (cap : Nat) : Enough c cap ↔ 55709408628591633562 ≤ cap := by
  have pop : catalogue.optional.count = 55709408628591633562 := by
    change catalogue.count+1 = _
    rw [population]
  rw [← pop]
  constructor
  · rintro ⟨save,load,bound,law⟩
    refine catalogue.optional.minimum (fun q => save (representative c q)) ?_ _ (fun _ => bound _)
    intro a b eq
    apply distinct
    intro tail
    rw [← law,← law,eq]
  · intro le
    refine ⟨fun xs => catalogue.optional.rank (identify c xs),
      fun r tail => run c (catalogue.optional.unrank r) tail,
      fun xs => Nat.lt_of_lt_of_le (catalogue.optional.bound _) le,?_⟩
    intro xs tail
    simp only [catalogue.optional.decode,refines]

theorem width (c : Convention) (w : Nat) : Enough c (2^w) ↔ 66 ≤ w := by
  rw [minimum]
  constructor
  · intro le
    by_cases big : 66 ≤ w
    · exact big
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show w ≤ 65 by omega)
    omega
  · exact fun h => Nat.le_trans (by decide) (Nat.pow_le_pow_right (show 0 < 2 by decide) h)

end RCompress.Container.Tiles.Cut
