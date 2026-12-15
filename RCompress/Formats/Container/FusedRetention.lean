import RCompress.Formats.Container.FusedArchive

namespace RCompress.Container.Stream.Match.Residency
open Wire

structure Held where
  past : Nat
  future : Nat
  deriving BEq, Repr

def Held.le (x y : Held) := y.past ≤ x.past ∧ x.future ≤ y.future
def Held.total (x : Held) := x.past+x.future
def Held.separate (x : Held) := x.past = 0 ∨ x.future = 0

theorem self (x : Held) : x.le x := ⟨Nat.le_refl _,Nat.le_refl _⟩

def Hop (x y : Held) := x.le y ∧ y.future ≤ x.future+1

theorem steady (x : Held) : Hop x x := ⟨self x,Nat.le_succ _⟩

theorem chain {x y z : Held} (a : x.le y) (b : y.le z) : x.le z :=
  ⟨Nat.le_trans b.1 a.1,Nat.le_trans a.2 b.2⟩

def amount : Carry → Nat → Held
  | .pending x xs,_ => ⟨Debt.bytes (x::xs),0⟩
  | .future rev,k => ⟨0,Debt.bytes rev+k⟩

def copied : Buffer → Nat
  | .compare .. => 0
  | .copy _ bs => bs.length

abbrev Middle := Scanner.Both Reg Nat Buffer

def partialBytes : Middle → Nat
  | .inl _ => 0
  | .inr (_,u) => copied u

def pending : Match.Waiting → Nat
  | .inl _ => 0
  | .inr (_,u) => partialBytes u

def mark : Match.Cursor → Held
  | .boundary q => amount q 0
  | .inside q t => amount q (pending t)

def held : Match.Progress → Held
  | .inl ((_,q),_) => amount q 0
  | .inr (_,_,u) => mark u

theorem separate (x : Match.Progress) : (held x).separate := by
  have h (q : Carry) (n : Nat) : (amount q n).separate := by
    cases q <;> simp [amount,Held.separate]
  rcases x with ⟨⟨i,q⟩,r⟩|⟨i,n,(_|_)⟩ <;> exact h _ _

def Moves {σ : Type} (fromState : Held) (old : Carry) (extra : σ → Nat) :
    Gate σ Carry → Prop
  | .reject => True
  | .accept q => Hop fromState (amount q 0)
  | .need t => Hop fromState (amount old (extra t))

theorem check (e : Entry) (es : List Entry) (rest : Bytes) :
    Moves (amount (.pending e es) 0) (.pending e es) copied (expect (start es) rest) := by
  cases rest with
  | nil =>
    cases es <;> simp [Moves,expect,amount,start,Hop,Held.le,Debt.bytes]
  | cons => exact steady _

theorem grow (es : List Entry) (ptr n : Nat) (bs : Bytes) (a : Nat) (le : a ≤ bs.length)
    (upper : bs.length ≤ a+1) :
    Moves (amount (.future es) a) (.future es) copied (save ptr es bs n) := by
  cases n <;> simp [save,Moves,amount,copied,Hop,Held.le,Debt.bytes] <;> omega

end RCompress.Container.Stream.Match.Residency

namespace RCompress.Container.Stream.Match.Residency
open Wire

theorem enter (q : Carry) (p n : Nat) :
    Moves (amount q 0) q copied (content q p n).start := by
  cases q with
  | pending e es =>
    rw [content];split
    · exact check e es _
    · trivial
  | future es => exact grow es p n [] _ (Nat.le_refl _) (Nat.zero_le _)

theorem body (q : Carry) (p n : Nat) (t : Buffer) (b : UInt8) :
    Moves (amount q (copied t)) q copied ((content q p n).next t b) := by
  cases q with
  | pending e es =>
    rw [content]
    split
    · cases t with
      | compare x xs =>
        change Moves _ _ _ (if b = x then expect (start es) xs else .reject)
        split
        · exact check e es _
        · trivial
      | copy => trivial
    · trivial
  | future es =>
    cases t with
    | compare => trivial
    | copy k rev => exact grow es p k (b::rev) rev.length (by simp) (by simp)

theorem middle (q : Carry) (p : Nat) (g : Gate Reg Nat) :
    Moves (amount q 0) q partialBytes (Scanner.left (content q p) g) := by
  cases g with
  | need => exact steady _
  | reject => trivial
  | accept n =>
    have h := enter q p n
    rw [Scanner.left]
    cases eq : (content q p n).start <;> rw [eq] at h <;> exact h

theorem next (q : Carry) (p : Nat) (t : Middle) (b : UInt8) :
    Moves (amount q (partialBytes t)) q partialBytes ((payload q p).next t b) := by
  rw [payload]
  split
  · rcases t with r|⟨n,u⟩
    · exact middle q p (number.next r b)
    · have h := body q p n u b
      change Moves _ _ _ (Scanner.right (σ := Reg) n ((content q p n).next u b))
      cases eq : (content q p n).next u b <;> rw [eq] at h <;> exact h
  · trivial

theorem beginRow (q : Carry) (g : Gate Reg Nat) :
    Moves (amount q 0) q pending (Scanner.left (payload q) g) := by
  cases g with
  | need => exact steady _
  | reject => trivial
  | accept p =>
    rw [Scanner.left,payload]
    split
    · exact steady _
    · trivial

theorem reading (q : Carry) (t : Match.Waiting) (b : UInt8) :
    Moves (amount q (pending t)) q pending ((row q).next t b) := by
  rcases t with r|⟨p,u⟩
  · exact beginRow q (number.next r b)
  · have h := next q p u b
    change Moves _ _ _ (Scanner.right (σ := Reg) p ((payload q p).next u b))
    cases eq : (payload q p).next u b <;> rw [eq] at h <;> exact h

end RCompress.Container.Stream.Match.Residency

namespace RCompress.Container.Stream.Match.Residency
open Wire

theorem dispatched {z : Held} {q : Carry} {g : Gate Waiting Carry} {r : Match.Cursor}
    (moves : Moves z q pending g) (ok : Recurrence.update q g = some r) : Hop z (mark r) := by
  cases g <;> cases ok <;> exact moves

theorem rows {a b : Match.Cursor} {v : UInt8} (ok : input.step a v = some b) :
    Hop (mark a) (mark b) := by
  cases a with
  | boundary q => exact dispatched (reading q (.inl 1) v) ok
  | inside q t => exact dispatched (reading q t v) ok

theorem pointer (i : Nat) (q : Carry) (g : Gate Reg Nat) {u : Progress}
    (ok : Handoff.place beginRows (i,q) g = some u) : Hop (amount q 0) (held u) := by
  cases g <;> cases ok <;> exact steady _

theorem step {x y : Progress} {b : UInt8} (ok : stream.step x b = some y) :
    Hop (held x) (held y) := by
  rcases x with ⟨⟨i,q⟩,r⟩|⟨i,r,z⟩
  · exact pointer i q (number.next r b) ok
  · change (((input.step z b).map (fun t => (i,r,t))).map Sum.inr) = some y at ok
    rw [Option.map_map] at ok
    obtain ⟨v,yes,rfl⟩ := Option.map_eq_some_iff.mp ok
    exact rows yes

theorem offer {x y : Progress} {xs : Bytes} (ok : stream.offer x xs = some y) :
    (held x).le (held y) := by
  induction xs generalizing x with
  | nil =>
    change some x = some y at ok
    cases ok
    exact self _
  | cons b bs ih =>
    rw [Consumer.offer,List.foldlM_cons] at ok
    obtain ⟨z,first,rest⟩ := Option.bind_eq_some_iff.mp ok
    exact chain (step first).1 (ih rest)

theorem initial (i : Nat) (prior : List Entry) :
    held (openDir i (start prior)) = ⟨Debt.bytes prior,0⟩ := by
  cases prior <;> rfl

theorem complete {z : Progress} {out : Debt} (hit : stream.close z = some out) :
    held z = ⟨0,out.volume⟩ := by
  rcases z with ⟨_,_⟩|⟨i,r,st⟩
  · contradiction
  cases st with
  | inside => contradiction
  | boundary q =>
    cases q with
    | pending => contradiction
    | future rev =>
      change some (Debt.due i r rev.reverse) = _ at hit
      cases hit
      simp [held,mark,amount,Debt.volume,Debt.live,Debt.bytes]

end RCompress.Container.Stream.Match.Residency

namespace RCompress.Container.Stream.Match.Residency
open Wire

def Within (z : Progress) (xs : Bytes) (budget : Nat) :=
  ∀ a b, xs = a++b → ∀ y, stream.offer z a = some y → (held y).total ≤ budget

theorem peak {xs : Bytes} {z : Progress} {out : Debt} (done : stream.finish z xs = some out)
    (budget : Nat) : Within z xs budget ↔
      max (held z).past out.volume ≤ budget := by
  obtain ⟨t,trace,final⟩ := Option.bind_eq_some_iff.mp done
  have eq := complete final
  constructor
  · intro bounded
    have a := bounded [] xs rfl z rfl
    have b := bounded xs [] (by simp) t trace
    rw [eq] at b
    simp only [Held.total] at a b
    omega
  · intro le a b split y live
    have old := (offer live).1
    rw [split,Consumer.append,live,Option.bind_some] at trace
    have next := (offer trace).2
    rw [eq] at next
    have oneSide := separate y
    unfold Held.total
    unfold Held.separate at oneSide
    simp only at next
    omega

theorem budget {prior : List Entry} {i : Nat} {xs : Bytes} {out : Debt}
    (hit : stream.finish (openDir i (start prior)) xs = some out) (m : Nat) :
    Within (openDir i (start prior)) xs m ↔ max (Debt.bytes prior) out.volume ≤ m := by
  rw [peak hit,initial]

end RCompress.Container.Stream.Match.Residency

namespace RCompress.Container.Stream.Match.Residency
open Wire

theorem growth {x y : Progress} {xs : Bytes} (ok : stream.offer x xs = some y) :
    (held y).future ≤ (held x).future + xs.length := by
  induction xs generalizing x with
  | nil =>
    change some x = some y at ok
    cases ok;exact Nat.le_refl _
  | cons b bs ih =>
    rw [Consumer.offer,List.foldlM_cons] at ok
    obtain ⟨z,first,rest⟩ := Option.bind_eq_some_iff.mp ok
    have cost := (step first).2
    have later := ih rest
    rw [List.length_cons]
    omega

theorem partial_budget {prior : List Entry} {i : Nat} {xs : Bytes} {z : Progress}
    (hit : stream.offer (openDir i (start prior)) xs = some z) :
    (held z).total ≤ max (Debt.bytes prior) xs.length := by
  have past := (offer hit).1
  have future := growth hit
  rw [initial] at past future
  have separate := separate z
  simp only [Held.total,Held.separate] at past future separate ⊢
  omega

theorem all_prefixes (prior : List Entry) (i : Nat) (xs : Bytes) :
    Within (openDir i (start prior)) xs (max (Debt.bytes prior) xs.length) := by
  intro a b eq z hit
  have := partial_budget hit
  rw [eq,List.length_append]
  omega

end RCompress.Container.Stream.Match.Residency
