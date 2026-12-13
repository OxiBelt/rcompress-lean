import RCompress.Cost.InputBound

namespace RCompress.Brotli.Micro.Split
open Wire Rolling

def rest : Signal → Bits
  | .bad => []
  | .emit _ _ r | .stop _ r | .move _ r => r

variable {k q : Nat} {u v : State} {bs r : Bits} {sent : Bytes}
  {s : Resume.Stage} {node : Node}

theorem kickRest (q : Nat) (a : Node) (bits : Bits) : rest (kick q a bits) = bits := by
  rw [kick];split <;> rfl

theorem advancing (rel : Rel sent u s) (next : Rolling.advance k u bs = .more v r) :
    r <:+ bs := by
  obtain ⟨_,hit,_⟩ := simulates rel (progressing ⟨_,_,rel⟩ next).1
  obtain ⟨a,_,eq⟩ := (Resume.read_iff (by omega : (8-bs.length%8+bs.length)%8=0)).mp hit
  exact ⟨a,eq.symm⟩

theorem pending (rel : Rel sent u s) (k q : Nat) (bs : Bits) :
    rest (existing q (Quota.event k q u bs)) <:+ bs := by
  cases hit : Quota.event k q u bs with
  | send x r => exact advancing rel (Quota.ordered hit)
  | pending z =>
    cases z with
    | more v r =>
      rw [existing,kickRest];exact advancing rel (Quota.pending hit)
    | pause v r =>
      obtain ⟨rfl,rfl,_⟩ := paused ⟨_,_,rel⟩ (Quota.pending hit)
      exact List.suffix_refl _

theorem readSuffix {α : Type} {x : α} {g : Grammar α} (hit : g.run bs = some (x,r)) : r <:+ bs := by
  obtain ⟨_,_,rfl⟩ := (Grammar.run_iff ..).mp hit
  exact List.suffix_append _ _

theorem outerSuffix (rel : Rel sent u s) (k q : Nat) (bs : Bits) :
    rest (engage k q u bs) <:+ bs := by
  have fallback := pending rel k q bs
  cases rel with
  | @body _ e b h f c cats m valid =>
    cases m with
    | zero => exact fallback
    | succ n =>
      dsimp only [engage]
      split
      · exact fallback
      next hit =>
        split
        · exact readSuffix hit
        · exact fallback
  | @payload _ e b h f kind valid =>
    cases kind with
    | raw n =>
      dsimp only [engage,raw]
      split
      · exact fallback
      split
      · exact List.nil_suffix
      next hit => rw [kickRest];exact readSuffix hit
    | _ => exact fallback
  | _ => exact fallback

theorem nextSuffix (ok : Ready k node) (bs : Bits) (q : Nat) :
    rest (step k q node bs) <:+ bs := by
  obtain ⟨_,_,sim⟩ := ok
  cases sim with
  | outer rel => exact outerSuffix rel k q bs
  | inner =>
    rw [step];split
    · rw [afterInsert];split
      · exact List.suffix_refl _
      split
      · exact List.suffix_refl _
      next hit =>
        split
        · exact List.nil_suffix
        · dsimp only [pay];split
          · exact readSuffix hit
          · rw [kickRest];exact readSuffix hit
    · rw [readOne];split
      · exact List.suffix_refl _
      next hit => rw [kickRest];exact readSuffix hit

theorem driveSuffix {node : Node} (ok : Ready k node) (bs : Bits) (q : Nat) :
    rest (drive k q node bs ok) <:+ bs := by
  have stepOk := nextSuffix ok bs q
  rw [drive];split
  next z r hit =>
    rw [hit] at stepOk
    exact (driveSuffix (ok.continueTo hit).1 r q).trans stepOk
  all_goals
    rename_i hit;rw [hit] at stepOk;exact stepOk
termination_by score k node bs
decreasing_by apply (ok.continueTo (q := q) _).2;assumption

end RCompress.Brotli.Micro.Split
