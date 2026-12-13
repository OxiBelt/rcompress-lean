import RCompress.Spec.BoundedNode

namespace RCompress.Brotli.Micro
open Wire Rolling

def Certified : Signal → Prop
  | .stop u r => Sound u ∧ Stuck r u
  | .bad => True
  | .move u _ => Sound u
  | .emit _ next _ => Sound (next ())

variable {sent : Bytes} {k q : Nat} {s : Resume.Stage} {u v : State} {a : Node} {bs r : Bits}

theorem same {a : Node} (ok : Sound a) : Sound a.drain := by
  cases a with
  | outer state => cases state <;> exact ok
  | inner => exact ok

theorem kickReady (q : Nat) (ok : Sound a) (bs : Bits) : Certified (kick q a bs) := by
  rw [kick];split
  · exact same ok
  · exact ok

theorem ordinaryStep (rel : Rel sent u s) (size : HasTables u)
    (go : Rolling.advance k u bs = .more v r) : HasTables v := by
  obtain ⟨hit,_⟩ := progressing ⟨_,_,rel⟩ go
  obtain ⟨_,step,next⟩ := simulates rel hit
  have align : (8-bs.length%8+bs.length)%8 = 0 := by omega
  obtain ⟨_,spec,_⟩ := (Resume.read_iff align).mp step
  exact (normal next).mpr (Limit.progressed ((normal rel).mp size) spec)

theorem existingReady (rel : Rel sent u s) (size : HasTables u)
    (stuck : Stuck bs (.outer u)) :
    Certified (existing q (Quota.event k q u bs)) := by
  cases hit : Quota.event k q u bs with
  | send x r =>
    have ok := ordinaryStep rel size (Quota.ordered hit)
    exact ok
  | pending z =>
    cases z with
    | more v r =>
      exact kickReady q (a := .outer v) (ordinaryStep rel size (Quota.pending hit)) r
    | pause v r =>
      obtain ⟨rfl,rfl,_⟩ := paused ⟨_,_,rel⟩ (Quota.pending hit)
      exact ⟨size,stuck⟩

theorem engageReady (rel : Rel sent u s) (size : HasTables u) (k q : Nat) (bs : Bits) :
    Certified (engage k q u bs) := by
  cases rel with
  | @body _ e b h f c cats m ok =>
    obtain ⟨table,classes⟩ := (show Limit.Table c ∧ Limit.Caps cats from size)
    cases m with
    | zero =>
      apply existingReady (q := q) (k := k) (.body ok) size
      intro cmd i left hit;omega
    | succ n =>
      dsimp only [engage]
      cases tag : (Brotli.command c cats.commands).run bs with
      | none =>
        exact existingReady (q := q) (k := k) (.body ok) size (by simp [Stuck,Limit.Missing,tag])
      | some pair =>
        obtain ⟨⟨cmd,i⟩,tail⟩ := pair
        dsimp only
        split
        next yes =>
          have active := (Limit.commandBits table classes.commands tag).2.2
          exact ⟨table,classes.literals,active,classes.distances⟩
        next no =>
          apply existingReady (q := q) (k := k) (.body ok) size
          intro cmd' i' left hit
          rw [tag] at hit;cases hit;exact no
  | @payload _ e b h f kind ok =>
    cases kind with
    | raw n =>
      dsimp only [engage,raw]
      split
      · exact existingReady (q := q) (k := k) (.payload ok) size trivial
      split
      · trivial
      next xs r hit =>
        exact kickReady q (a := .outer (.payload e (b.add xs) f (.raw (n-room q b n bs)))) trivial r
    | _ => exact existingReady (q := q) (k := k) (.payload ok) size trivial
  | head ok => exact existingReady (q := q) (k := k) (.head ok) size trivial
  | start => exact existingReady (q := q) (k := k) .start size trivial
  | done ok => exact existingReady (q := q) (k := k) (.done ok) size trivial

end RCompress.Brotli.Micro
