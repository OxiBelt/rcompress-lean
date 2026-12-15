import RCompress.Formats.Container.DirectoryFeed

namespace RCompress.Wire.Segment

structure Pending (σ : Type) where
  more : Nat
  state : σ
  deriving Repr, BEq

variable {σ α : Type}

def gate (p : Consumer σ α) (s : σ) : Nat → Gate (Pending σ) α
  | 0 => match p.close s with
    | some a => .accept a
    | none => .reject
  | n+1 => .need ⟨n,s⟩

def next (p : Consumer σ α) (q : Pending σ) (b : UInt8) :=
  match p.step q.state b with
  | none => Gate.reject
  | some z => gate p z q.more

def scanner (p : Consumer σ α) (s : σ) (n : Nat) : Scanner (Pending σ) α :=
  ⟨gate p s n,next p⟩

theorem zero (p : Consumer σ α) (s initial : σ) (m : Nat) (xs : Bytes) :
    (scanner p initial m).fromState (gate p s 0) xs = (p.close s).map (·,xs) := by
  rw [gate]
  cases p.close s with
  | none => exact Scanner.reject_eq _ _
  | some => rw [Scanner.accept_eq];rfl

theorem law (p : Consumer σ α) (initial : σ) (m n : Nat) (s : σ)
    (xs tail : Bytes) (a : α) :
    (scanner p initial m).fromState (gate p s n) xs = some (a,tail) ↔
      ∃ raw : Bytes, raw.length = n ∧ xs = raw++tail ∧ p.finish s raw = some a := by
  induction n generalizing s xs with
  | zero =>
    rw [zero,Option.map_eq_some_iff]
    constructor
    · rintro ⟨v,hit,eq⟩
      cases eq
      exact ⟨[],rfl,rfl,hit⟩
    · rintro ⟨raw,len,rfl,done⟩
      obtain rfl := List.eq_nil_of_length_eq_zero len
      exact ⟨_,done,rfl⟩
  | succ n ih =>
    cases xs with
    | nil =>
      constructor
      · intro hit;contradiction
      · rintro ⟨raw,len,eq,_⟩
        have := congrArg List.length eq
        rw [List.length_append,List.length_nil] at this;omega
    | cons b xs =>
      rw [gate,Scanner.need_eq]
      change (scanner p initial m).fromState (next p ⟨n,s⟩ b) xs = _ ↔ _
      rw [next]
      dsimp only
      cases hit : p.step s b with
      | none =>
        rw [Scanner.reject_eq]
        refine ⟨by simp,?_⟩
        rintro ⟨_|⟨x,raw⟩,len,eq,done⟩
        · contradiction
        obtain ⟨rfl,rfl⟩ := List.cons.inj eq
        rw [Consumer.first,hit] at done
        contradiction
      | some u =>
        rw [ih]
        constructor
        · rintro ⟨raw,len,rfl,done⟩
          exact ⟨b::raw,by simp [len],rfl,by rw [Consumer.first,hit];exact done⟩
        · rintro ⟨_|⟨x,raw⟩,len,eq,done⟩
          · contradiction
          obtain ⟨rfl,rfl⟩ := List.cons.inj eq
          rw [Consumer.first,hit] at done
          exact ⟨_,Nat.succ.inj len,rfl,done⟩

end RCompress.Wire.Segment

namespace RCompress.Wire.Segment

variable {σ α : Type} {p : Consumer σ α} {initial s : σ} {m n : Nat}
    {xs tail : Bytes} {a : α} {t : Pending σ}

theorem exact :
    (scanner p s n).read xs = some (a,tail) ↔
      ∃ raw : Bytes, raw.length = n ∧ xs = raw++tail ∧ p.finish s raw = some a :=
  law ..

theorem waiting :
    (scanner p initial m).feed (gate p s n) xs = (.need t,tail) ↔
      tail = [] ∧ n = xs.length+t.more+1 ∧ p.offer s xs = some t.state := by
  induction n generalizing xs s with
  | zero =>
    rw [gate]
    cases p.close s <;> simp [Scanner.accepted,Scanner.rejected]
  | succ n ih =>
    cases xs with
    | nil =>
      obtain ⟨left,state⟩ := t
      simp [gate,Scanner.feed,Consumer.offer,eq_comm,and_comm]
    | cons b xs =>
      rw [gate,Scanner.feed]
      change (scanner p initial m).feed (next p ⟨n,s⟩ b) xs = _ ↔ _
      rw [next]
      simp only [Consumer.offer,List.foldlM_cons,List.length_cons]
      cases h : p.step s b with
      | none => simp [Scanner.rejected]
      | some v =>
        rw [ih]
        simp only [Consumer.offer,Option.bind_eq_bind,Option.bind_some]
        rw [show xs.length+1+t.more = xs.length+t.more+1 by omega]
        simp

theorem calls (p : Consumer σ α) (s : σ) (n : Nat) (xs : Bytes) :
    (scanner p s n).calls (scanner p s n).start xs ≤ min xs.length n := by
  apply Scanner.call_limit
  intro ys q rest hit
  have h := (waiting (n := n) (s := s) (p := p) (initial := s) (m := n)
    (t := q) (xs := ys) (tail := rest)).mp hit
  omega

theorem used (ok : (scanner p s n).read xs = some (a,tail)) :
    (scanner p s n).calls (scanner p s n).start xs = n := by
  have h := (scanner p s n).cost (scanner p s n).start xs
  rw [Scanner.accepted_iff.mp ok] at h
  obtain ⟨raw,rfl,rfl,_⟩ := exact.mp ok
  simpa using h

end RCompress.Wire.Segment
