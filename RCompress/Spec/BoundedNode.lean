import RCompress.Spec.Await

namespace RCompress.Brotli.Micro
open Wire Rolling

def HasTables : State → Prop
  | .body _ _ _ c cats _ => Limit.Table c ∧ Limit.Caps cats
  | _ => True

def Sound : Node → Prop
  | .outer u => HasTables u
  | .inner t _ => Limit.Table t.tables ∧ Limit.Caps t.cats

def Stuck (bs : Bits) : Node → Prop
  | .outer (.body _ _ _ c cats n) => Limit.Missing c cats n bs
  | .outer _ => True
  | .inner t b =>
    if t.remaining = 0 then t.budget ≠ 0 ∧ (t.dist b).run bs = none
    else (t.letter b).run bs = none

def limit : Node → Nat
  | .outer (.start _ _ ext) => if ext then 14 else 7
  | .outer (.head ..) => 31
  | .outer (.payload e _ _ (.coded _)) => Limit.ceiling e.large
  | .outer (.body _ _ _ c _ k) => if k = 0 then 0 else Limit.fullCommand c.params
  | .outer (.done ..) => 8
  | .outer _ => 1
  | .inner t _ => if t.remaining = 0 then Limit.referenceBits t.tables.params else 69

def Flushed (bs : Bits) : Node → Prop
  | .outer (.payload _ _ _ (.raw _)) | .outer (.payload _ _ _ (.metadata _)) => bs = []
  | _ => True

variable {u : State} {sent : Bytes} {s : Resume.Stage} {bs : Bits}

theorem normal (matchState : Rel sent u s) :
    HasTables u ↔ Limit.Sized s := by cases matchState <;> rfl

theorem outerLimit (state : Rel sent u s) :
    limit (.outer u) = Limit.maxPending s := by
  cases state with
  | @payload _ _ _ _ _ kind _ => cases kind <;> rfl
  | _ => rfl

theorem unparsed (state : Rel sent u s) (stuck : Stuck bs (.outer u)) :
    Limit.Attended bs s := by cases state <;> exact stuck

theorem emptied (state : Rel sent u s) (raw : Flushed bs (.outer u)) :
    Limit.Clear bs s := by
  cases state with
  | @payload _ _ _ _ _ kind _ => cases kind <;> exact raw
  | _ => trivial

theorem noMore {v : View} {node : Node} {out input : Bytes} {k : Nat}
    (state : Sim k sent node v) (stable : Sound node) (raw : Flushed bs node)
    (stuck : Stuck bs node) (paused : Quiet k bs v)
    (yes : Future k v bs input = some out) : bs.length < limit node := by
  cases state with
  | outer rel cap =>
    rw [outerLimit rel]
    exact Limit.waiting ((normal rel).mp stable) (unparsed rel stuck)
      (emptied rel raw) paused yes
  | @inner t b h valid cap =>
    obtain ⟨⟨u,r⟩,got,_⟩ := Option.bind_eq_some_iff.mp yes
    change t.eval h (bs++unpack input) = some (u,r) at got
    rw [Stuck] at stuck
    rw [limit]
    split
    next done =>
      rw [ite_eq_left done,dist_eq valid] at stuck
      rw [ref_step done stuck.1] at got
      obtain ⟨⟨⟨v,a⟩,tail⟩,head,_⟩ := Option.bind_eq_some_iff.mp got
      have high := (Limit.refBits stable.1 stable.2.distances head).1
      obtain ⟨_,ok,eq⟩ := (Grammar.run_iff ..).mp head
      have low := Grammar.incomplete stuck.2 ok eq
      have := congrArg List.length eq
      simp only [List.length_append] at high this;omega
    next nz =>
      rw [ite_eq_right nz,letter_eq valid] at stuck
      rw [Micro.split (Nat.pos_of_ne_zero nz)] at got
      obtain ⟨⟨⟨x,a⟩,tail⟩,head,_⟩ := Option.bind_eq_some_iff.mp got
      have high := (Limit.literalBits stable.1 stable.2.literals head).1
      obtain ⟨_,ok,eq⟩ := (Grammar.run_iff ..).mp head
      have low := Grammar.incomplete stuck ok eq
      have := congrArg List.length eq
      simp only [List.length_append] at high this;omega

end RCompress.Brotli.Micro
