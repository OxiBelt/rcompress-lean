import RCompress.Formats.Container.FrameFeed
import RCompress.Formats.Container.Ordering

namespace RCompress.Container.Stream.Order

inductive Mode where
  | ready
  | ended
  | header
  | openPart
  deriving Repr, BEq, DecidableEq

/-- Padding has already been erased. Reject a header inside
    an open resource immediately, before inspecting its successor. -/
def step : Mode → Event → Option Mode
  | .openPart, .part .middle => some .openPart
  | .openPart, .part .last => some .ended
  | .openPart, .other => some .openPart
  | .openPart, _ => none
  | _, .part .whole => some .ended
  | _, .part .first => some .openPart
  | .header, _ => none
  | _, .before => some .header
  | .ended, .after => some .ready
  | _, .other => some .ready
  | _, _ => none

def done : Mode → Bool
  | .ready | .ended => true
  | _ => false

def walk : Option Mode → Nat → List Event → Option Nat
  | none, _, _ => none
  | some m, k, [] => if done m then some k else none
  | some m, k, e::es => walk (step m e) (k+e.starts.toNat) es

def classify (opened : Bool) (prev : Event) : Option Mode :=
  if opened then
    if prev = .before then none else some .openPart
  else if prev = .before then some .header
    else if prev.ends then some .ended else some .ready

def Possible (opened : Bool) (prev : Event) := opened = true → prev.ends = false

end RCompress.Container.Stream.Order

namespace RCompress.Container.Stream.Order

theorem advance (o : Bool) (p e : Event) (ok : Possible o p) :
    (classify o p).bind (fun m => step m e) =
      if Adjacent p e then (move o e).bind (fun b => classify b e) else none := by
  cases o <;> cases p
  all_goals try cases ‹Part›
  all_goals cases e
  all_goals try cases ‹Part›
  all_goals first | rfl | decide | exact absurd ok (by unfold Possible;decide)

theorem coherent {o b : Bool} {e : Event} (hit : move o e = some b) : Possible b e := by
  cases e with
  | part p =>
    cases p <;> cases o <;>
      simp [move,Part.starts,Part.ends,Possible,Event.ends] at hit ⊢ <;> simp_all
  | _ => simp [Possible,Event.ends]

theorem finish (o : Bool) (p : Event) (k : Nat) :
    walk (classify o p) k [] = if !o && decide (p ≠ .before) then some k else none := by
  cases o <;> cases p
  all_goals try rfl
  all_goals cases ‹Part› <;> rfl

end RCompress.Container.Stream.Order

namespace RCompress.Container.Stream.Order

theorem walk_cons (q : Option Mode) (k : Nat) (e : Event) (es : List Event) :
    walk q k (e::es) = walk (q.bind (fun m => step m e)) (k+e.starts.toNat) es := by
  cases q <;> cases es <;> rfl

theorem same (xs : List Event) (o : Bool) (p : Event) (k : Nat) (ok : Possible o p) :
    walk (classify o p) k xs = scan o p k xs := by
  induction xs generalizing o p k with
  | nil => rw [finish,scan]
  | cons e es ih =>
    rw [walk_cons,advance o p e ok,scan]
    by_cases h : Adjacent p e
    · rw [ite_eq_left h,ite_eq_left h]
      cases a : move o e with
      | none => cases es <;> rfl
      | some b => exact ih _ _ _ (coherent a)
    · rw [ite_eq_right h,ite_eq_right h];cases es <;> rfl

theorem exact {xs : List Event} {n : Nat} :
    walk (some .ready) 0 xs = some n ↔ ValidOrder xs ∧ n = xs.countP Event.starts := by
  rw [show some Mode.ready = classify false .other from rfl,
    same _ _ _ _ (by simp [Possible]),scan_iff]
  simp [ValidOrder,and_assoc]

theorem early (es : List Event) (k : Nat) : scan true .before k es = none :=
  by rw [← same es true .before k (by simp [Possible,Event.ends])];cases es <;> rfl

end RCompress.Container.Stream.Order

namespace RCompress.Container.Stream.Order

def update (q : Option Mode) (e : Event) := q.bind (fun m => step m e)

def accept (q : Option Mode) := (q.map done).getD false

def state (xs : List Event) := xs.foldl update (some .ready)

def test (q : Option Mode) (xs : List Event) := accept (xs.foldl update q)

theorem agreement (q : Option Mode) (k : Nat) (es : List Event) :
    (walk q k es).isSome = test q es := by
  induction es generalizing q k with
  | nil =>
    cases q with
    | none => rfl
    | some m => cases m <;> rfl
  | cons e es ih => rw [walk_cons,ih];rfl

theorem valid (xs : List Event) : test (some .ready) xs ↔ ValidOrder xs := by
  rw [← agreement _ 0,Option.isSome_iff_exists]
  simp only [exact,exists_eq_right]

theorem extend (pre tail : List Event) : ValidOrder (pre++tail) ↔ test (state pre) tail := by
  rw [← valid,test,List.foldl_append]
  rfl

def rank : Option Mode → Nat
  | none => 0
  | some .ready => 1
  | some .ended => 2
  | some .header => 3
  | some .openPart => 4

theorem fits (q : Option Mode) : rank q < 5 := by
  rcases q with _|(_|_|_|_) <;> decide

theorem injective (x y : Option Mode) (eq : rank x = rank y) : x = y := by
  rcases x with _|(_|_|_|_) <;> rcases y with _|(_|_|_|_) <;>
    first | rfl | contradiction

end RCompress.Container.Stream.Order

namespace RCompress.Container.Stream.Order

def representatives (i : Fin 5) : List Event :=
  match i.val with
  | 0 => [.after]
  | 1 => []
  | 2 => [.part .whole]
  | 3 => [.before]
  | _ => [.part .first]

def probes : List (List Event) := [[],[.after],[.part .whole],[.part .last]]

def answers (pre : List Event) :=
  probes.map fun tail => test (state pre) tail

theorem separate : ∀ i j : Fin 5,
    answers (representatives i) = answers (representatives j) → i = j := by decide +kernel

def Sufficient (k : Nat) :=
  ∃ encode : List Event → Nat, (∀ a, encode a < k) ∧
    ∀ a b, encode a = encode b → ∀ tail, ValidOrder (a++tail) ↔ ValidOrder (b++tail)

theorem minimum (k : Nat) : Sufficient k ↔ 5 ≤ k := by
  constructor
  · rintro ⟨encode,fitsAll,law⟩
    let ids := Numbering.numbers 5 (by decide)
    refine ids.minimum (fun i => encode (representatives i)) ?_ _ (fun _ => fitsAll _)
    intro i j eq
    apply separate
    apply List.map_congr_left
    intro tail _
    have same := law _ _ eq tail
    rw [extend,extend] at same
    exact Bool.eq_iff_iff.mpr same
  · intro large
    refine ⟨fun pre => rank (state pre),fun _ => Nat.lt_of_lt_of_le (fits _) large,?_⟩
    intro a b eq tail
    rw [extend,extend,injective (state a) (state b) eq]

end RCompress.Container.Stream.Order

namespace RCompress.Container.Stream.Order.Sweep

def alphabet : List Event :=
  [.before,.part .whole,.part .first,.part .middle,.part .last,.after,.other]

def strings : Nat → List (List Event)
  | 0 => [[]]
  | n+1 => (strings n).flatMap fun xs => alphabet.map (· :: xs)

def observations (i : Nat) :=
  ((strings i).map answers).eraseDups.length

end RCompress.Container.Stream.Order.Sweep
