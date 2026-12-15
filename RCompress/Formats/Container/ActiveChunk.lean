import RCompress.Formats.Container.FramePauses
import RCompress.Formats.Container.ChunkFeed

namespace RCompress.Container.Stream.Sink
open Wire

variable {σ α : Type} {p : Sink σ α} {u : Cursor σ} {cap : Nat}
  {xs : Bytes} {t : Phase cap}

def Between (p : Sink σ α) (cap : Nat) (xs : Bytes) (u : Cursor σ) (t : Phase cap) :=
  ∃ pre rest, xs = pre++rest ∧ p.Delivered cap pre u ∧ rest ≠ [] ∧
    (chunk cap).feed (chunk cap).start rest = (.need t,[])

theorem snoc (p : Sink σ α) (cap : Nat) (xs : Bytes) (b : UInt8) :
    p.offer cap (xs++[b]) =
      (p.offer cap xs).bind (fun s => (p.consumer cap).step s b) := by
  rw [offer,Consumer.append,offer]
  simp [Consumer.offer]

theorem continues {f : Words.Push (Cursor σ) Chunk} {q : Cursor σ}
    {g : Gate (Phase cap) Chunk}
    (h : (Words.dispatch f q g).map (@Stage.words cap σ) = some (.words (.inside u t))) :
    u = q ∧ g = .need t := by
  cases g with
  | need y => cases h; exact ⟨rfl,rfl⟩
  | reject => contradiction
  | accept x =>
    cases e : f q x <;> simp [Words.dispatch,e] at h

theorem inside (hit : p.offer cap xs = some (.words (.inside u t))) :
    p.Between cap xs u t := by
  obtain ⟨ys,rfl⟩ : ∃ ys : Bytes, xs = ys.reverse :=
    ⟨xs.reverse,(List.reverse_reverse xs).symm⟩
  induction ys generalizing t with
  | nil => cases hit
  | cons a ys ih =>
    rw [List.reverse_cons,snoc] at hit
    rw [List.reverse_cons]
    obtain ⟨z,old,go⟩ := Option.bind_eq_some_iff.mp hit
    cases z with
    | header rem =>
      cases rem with
      | nil =>
        change (if a.toNat % 4 = 0 then _ else none) = _ at go
        split at go
        next =>
          obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp go
          cases eq
        next => contradiction
      | cons h r =>
        change (if h = a then some (Stage.header r) else none) = _ at go
        split at go <;> cases go
    | words state =>
      cases state with
      | boundary prior =>
        change (Words.dispatch (advance p.push) prior
          ((chunk cap).next (.inl 1) a)).map Stage.words = _ at go
        obtain ⟨rfl,next⟩ := continues go
        refine ⟨ys.reverse,[a],rfl,?_,by simp,?_⟩
        · cases u;exact boundary.mp old
        · change ((chunk cap).next (.inl 1) a,[]) = _
          rw [next]
      | inside prior s =>
        change (Words.dispatch (advance p.push) prior
          ((chunk cap).next s a)).map Stage.words = _ at go
        obtain ⟨rfl,next⟩ := continues go
        obtain ⟨pre,rest,eq,complete,_,fed⟩ := ih old
        refine ⟨pre,rest++[a],by rw [eq,List.append_assoc],complete,by simp,?_⟩
        rw [Scanner.resume,fed]
        change ((chunk cap).next s a,[]) = _
        rw [next]

end RCompress.Container.Stream.Sink

namespace RCompress.Container.Stream.Sink
open Wire

variable {σ α : Type} {p : Sink σ α} {u : Cursor σ} {cap : Nat}
  {xs : Bytes} {s t : Phase cap}

theorem continue_inside (p : Sink σ α) (u : Cursor σ)
    (live : (chunk cap).feed (.need s) xs = (.need t,[])) :
    (p.consumer cap).offer (.words (.inside u s)) xs = some (.words (.inside u t)) := by
  induction xs generalizing s with
  | nil => cases live;rfl
  | cons a xs ih =>
    rw [Scanner.need_cons] at live
    rw [Consumer.offer,List.foldlM_cons]
    change ((Words.dispatch (advance p.push) u ((chunk cap).next s a)).map
      Stage.words).bind _ = _
    cases h : (chunk cap).next s a with
    | need next =>
      rw [h] at live
      exact ih live
    | accept => rw [h,Scanner.accepted] at live;cases live
    | reject => rw [h,Scanner.rejected] at live;cases live

theorem resume_between (split : p.Between cap xs u t) :
    p.offer cap xs = some (.words (.inside u t)) := by
  obtain ⟨front,rest,rfl,done,ne,live⟩ := split
  have first : p.offer cap front = some (.words (.boundary u)) := by
    cases u;exact boundary.mpr done
  rw [offer,Consumer.append]
  unfold offer at first
  rw [first,Option.bind_some]
  cases rest with
  | nil => contradiction
  | cons a tail =>
    change (p.consumer cap).offer (.words (.inside u (.inl 1))) (a::tail) = _
    exact continue_inside p u live

theorem between_iff {parts : List Bytes} :
    p.paused cap parts = some (.words (.inside u t)) ↔ p.Between cap parts.flatten u t := by
  rw [paused_eq]
  exact ⟨inside,resume_between⟩

theorem decomposed {parts : List Bytes}
    (now : p.paused cap parts = some (.words (.inside u t))) :
    p.Delivered cap (parts.flatten.take u.1) u ∧
      Waiting t (parts.flatten.drop u.1) ∧
      0 < parts.flatten.length-u.1 ∧
      retained t ≤ parts.flatten.length-u.1 ∧
      parts.flatten.length-u.1 < 9+min cap full := by
  obtain ⟨pre,suffix,eq,done,ne,hit⟩ := between_iff.mp now
  have wait := waiting hit
  have cost := space wait
  have pos := done.1
  rw [eq,pos,List.take_left,List.drop_left,List.length_append,Nat.add_sub_cancel_left]
  exact ⟨done,wait,List.length_pos_iff.mpr ne,cost⟩

end RCompress.Container.Stream.Sink

namespace RCompress.Container.Stream.Sink
open Wire

theorem signature {σ α : Type} {p : Sink σ α} {cap : Nat}
    {rest : Bytes} {xs : Bytes} (h : p.offer cap xs = some (.header rest)) :
    xs ++ rest = Frame.signature := by
  obtain ⟨ys,rfl⟩ : ∃ ys : Bytes, xs = ys.reverse :=
    ⟨xs.reverse,(List.reverse_reverse xs).symm⟩
  induction ys generalizing rest with
  | nil => cases h;rfl
  | cons x ys ih =>
    rw [List.reverse_cons,snoc] at h
    obtain ⟨z,old,go⟩ := Option.bind_eq_some_iff.mp h
    cases z with
    | words q =>
      obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp go
      cases eq
    | header rem =>
      cases rem with
      | nil =>
        change (if x.toNat % 4 = 0 then _ else none) = _ at go
        split at go
        next =>
          obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp go
          cases eq
        next => contradiction
      | cons a as =>
        change (if a = x then some (Stage.header as) else none) = _ at go
        split at go
        next yes =>
          cases go
          rw [List.reverse_cons,List.append_assoc,List.singleton_append,← yes]
          exact ih old
        next => contradiction

theorem no_cut_inside {σ α : Type} {p : Sink σ α} {cap : Nat}
    {parts : List Bytes} {s : Cursor σ} {t : Phase cap}
    (h : p.paused cap parts = some (.words (.inside s t))) :
    p.packets cap parts = none := by
  change (p.paused cap parts).bind _ = _
  rw [h];rfl

end RCompress.Container.Stream.Sink
