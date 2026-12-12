import RCompress.Pipeline.ZstdPreview
import RCompress.Cost.ZstdSizing

namespace RCompress.Zstd.Preview
open Group RCompress.Zstd.Quotient

theorem prediction_floor (src : Source) (old : Tracks) {xs : Bytes} (small : xs.length ≤ 131072) :
    let bound := literalSize (Group.literals src xs) + lower (sequences src xs).length
    2 ≤ bound ∧ bound ≤ (propose src old xs).bytes := by
  have prior := projected src .rfc old.repeats [] small
  obtain ⟨ok,len,_,_,_⟩ := section_ok true old.tables prior small
  have good := Seq.defaultable_execution (by decide : 131072 ≤ 2^29-4) rfl ok
  have bound := section_lower good
  rw [len] at bound
  have pos : 1 ≤ literalSize (Group.literals src xs) := by
    simp only [literalSize,literalHeader]
    split <;> first | omega | split <;> omega
  have seq : 1 ≤ lower (sequences src xs).length := by unfold lower;split <;> omega
  refine ⟨Nat.add_le_add pos seq,?_⟩
  simp only [propose,issue,DP.coded_eq]
  exact Nat.add_le_add_left bound _

def admit (cap : Nat) (t : Ticket) := if t.bytes < cap then some t else none

def screen (cap : Nat) (src : Source) (old : Tracks) (xs : Bytes) : Option Ticket :=
  if cap ≤ 2 then none
  else
    let ts := src.tokens xs
    let pool := Group.pool ts
    let cost := literalSize pool
    let qs := groups 0 ts
    if cap ≤ cost + lower qs.length then none
    else admit cap (issue old pool cost qs)

theorem screened (cap : Nat) (src : Source) (old : Tracks) {xs : Bytes}
    (fit : xs.length ≤ 131072) :
    screen cap src old xs = admit cap (propose src old xs) := by
  obtain ⟨first,second⟩ := prediction_floor src old fit
  rw [screen]
  split
  next small => rw [admit,ite_eq_right (by omega)]
  next =>
    dsimp only
    split
    next clipped =>
      have le : cap ≤ (propose src old xs).bytes := Nat.le_trans clipped second
      rw [admit,ite_eq_right (Nat.not_lt.mpr le)]
    next => rfl

inductive Tree where
  | leaf (src : Source)
  | pair (a b : Tree)

def Tree.plan : Tree → Scheme
  | .leaf src => scheme src
  | .pair a b => combine a.plan b.plan

def race (old : Tracks) (xs : Bytes) (cap : Nat) : Tree → Option Ticket
  | .leaf src => screen cap src old xs
  | .pair a b =>
    match race old xs cap a with
    | none => race old xs cap b
    | some left =>
      match race old xs left.bytes b with
      | none => some left
      | some right => some right

theorem pair_law (x y : Ticket) (cap : Nat) :
    (match admit cap x with
    | none => admit cap y
    | some left =>
      match admit left.bytes y with
      | none => some left
      | some right => some right) = admit cap (prefer x y) := by
  by_cases left : x.bytes < cap
  · by_cases win : y.bytes < x.bytes
    · simp [admit,prefer,left,win,Nat.lt_trans win left]
    · simp [admit,prefer,left,win]
  · by_cases win : y.bytes < x.bytes
    · simp [admit,prefer,left,win]
    · have right : ¬ y.bytes < cap := by omega
      simp [admit,prefer,left,win,right]

theorem race_eq (old : Tracks) {xs : Bytes} (fit : xs.length ≤ 131072) (cap : Nat) (t : Tree) :
    race old xs cap t = admit cap (t.plan.forecast old xs) := by
  induction t generalizing cap with
  | leaf src => exact screened cap src old fit
  | pair a b left right =>
    simp only [race,left,right]
    exact pair_law (a.plan.forecast old xs) (b.plan.forecast old xs) cap

def guarded (t : Tree) (old : Tracks) (xs : Bytes) (last : Bool) : Block × Tracks :=
  let b := selectBlock last xs
  match race old xs b.payload.length t with
  | none => (b,old)
  | some winner => (winner.render.block last,winner.next)

theorem guarded_eq (t : Tree) (old : Tracks) {xs : Bytes} (fit : xs.length ≤ 131072) (last : Bool) :
    guarded t old xs last = select t.plan old xs last := by
  simp only [guarded,race_eq old fit,admit,select]
  by_cases win : (t.plan.forecast old xs).bytes < (selectBlock last xs).payload.length <;> simp [win]

def loop (t : Tree) (b : Nat) (old : Tracks) (xs : Bytes) (acc : List Block) : Nat → List Block
  | 0 => ((guarded t old xs true).1 :: acc).reverse
  | n+1 =>
    let parts := xs.splitAt b
    let first := guarded t old parts.1 false
    loop t b first.2 parts.2 (first.1 :: acc) n

theorem loop_eq (t : Tree) {b n : Nat} (small : b ≤ 131072) {xs : Bytes}
    (fit : xs.length ≤ (n+1)*b) (s : Tracks) (acc : List Block) :
    loop t b s xs acc n = emit t.plan b s xs acc n := by
  induction n generalizing s xs acc with
  | zero =>
    simp only [Nat.zero_add,Nat.one_mul] at fit
    rw [loop,emit,guarded_eq _ _ (Nat.le_trans fit small)]
  | succ n ih =>
    rw [Nat.succ_mul] at fit
    have le : (xs.take b).length ≤ 131072 := by rw [List.length_take];omega
    have bound : (xs.drop b).length ≤ (n+1)*b := by rw [List.length_drop];omega
    simp only [loop,emit,List.splitAt_eq,guarded_eq _ _ le,ih bound]

def guardedFrame (t : Tree) (b : Nat) (xs : Bytes) :=
  plainHeader.bytes ++ body (loop t (width b) noTracks xs [] (turns xs (width b)))

theorem guarded_frame (t : Tree) (b : Nat) (xs : Bytes) :
    guardedFrame t b xs = Group.frame t.plan.eager b xs := by
  rw [← frame_eq,guardedFrame,frame,loop_eq t (b := width b) (Nat.min_le_left ..) (enough xs b)]

end RCompress.Zstd.Preview
