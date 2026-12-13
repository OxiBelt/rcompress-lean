import RCompress.Formats.Zstd.StreamSeries

namespace RCompress.Wire.Scanner
variable {α β σ τ : Type}

def Emits (p : Scanner σ α) (valid : α → Prop) :=
  ∀ t b y, p.next t b = .accept y → valid y

theorem checked (p : Scanner σ α) (f : α → Option β) (valid : β → Prop)
    (h : ∀ a v, f a = some v → valid v) : Emits (p.filterMap f) valid := by
  intro t b y hit
  change filterGate f (p.next t b) = _ at hit
  cases e : p.next t b with
  | need | reject => rw [e] at hit;contradiction
  | accept x =>
    rw [e,filterGate] at hit
    cases eq : f x with
    | none => rw [eq] at hit;contradiction
    | some v =>
      rw [eq] at hit;cases hit
      exact h _ _ eq

theorem Emits.embed {p : Scanner σ α} {valid : α → Prop} (ok : Emits p valid)
    (tag : σ → τ) (project : τ → Option σ) : Emits (p.embed tag project) valid := by
  intro t b y hit
  simp only [Scanner.embed] at hit
  cases e : project t with
  | none => rw [e] at hit;contradiction
  | some s =>
    rw [e] at hit
    change pushGate tag (p.next s b) = _ at hit
    cases eq : p.next s b with
    | need | reject => rw [eq] at hit;contradiction
    | accept x => rw [eq] at hit;cases hit;exact ok s b _ eq

end RCompress.Wire.Scanner

namespace RCompress.Zstd.Incremental
open Wire

def Account (s : State) (t : State × Bytes) :=
  t.1.left+t.2.length = s.left ∧ t.2.length ≤ 131072

variable {p : Policy} {k : Nat} {s : State}

theorem accounting (p : Policy) (s : State) : ((machine p).reader s).Emits (Account s) := by
  rcases s with ⟨k,mode⟩
  change (scanner p k mode).Emits _
  cases mode with
  | frames seen =>
    apply Scanner.Emits.embed
    apply Scanner.checked
    rintro (_|h) z got
    · cases got;exact ⟨rfl,Nat.zero_le _⟩
    obtain ⟨_,_,_,rfl⟩ := begin_iff.mp got
    exact ⟨rfl,Nat.zero_le _⟩
  | check n =>
    apply Scanner.Emits.embed
    apply Scanner.Emits.embed
    apply Scanner.checked
    intro x y h
    rw [verify] at h
    split at h
    · cases h;exact ⟨rfl,Nat.zero_le _⟩
    · contradiction
  | payload ss =>
    apply Scanner.Emits.embed
    apply Scanner.Emits.embed
    apply Scanner.checked
    intro b t got
    obtain ⟨⟨ys,v⟩,_,next⟩ := Option.bind_eq_some_iff.mp got
    dsimp only at next
    split at next
    next fit =>
      obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp next
      cases eq
      simp only [Account,Array.length_toList];omega
    next => contradiction

abbrev Cursor := Driver.Cursor State Phase

def owner : Cursor → State
  | .fresh t | .pending t _ => t

theorem step_charge {c t : Cursor} {b : UInt8} {ys : Bytes}
    (got : (machine p).step c b = some (t,ys)) :
    Account (owner c) (owner t,ys) := by
  have charge (q : State) (st : Phase)
      (hit : Driver.settle q (((machine p).reader q).next st b) = some (t,ys)) :
      Account q (owner t,ys) := by
    cases eq : ((machine p).reader q).next st b with
    | reject => rw [eq] at hit;contradiction
    | need more =>
      rw [eq] at hit;cases hit;exact ⟨rfl,Nat.zero_le _⟩
    | accept pair =>
      obtain ⟨u,x⟩ := pair
      rw [eq] at hit;cases hit
      exact accounting _ _ _ _ _ eq
  cases c with
  | fresh q =>
    obtain ⟨first,eq⟩ := (machine p).active q
    rw [Driver.step,Driver.startByte,eq] at got
    exact charge q first got
  | pending q st => exact charge q st got

theorem feed_charge {c t : Cursor} {xs ys : Bytes}
    (got : (machine p).feed c xs = some (t,ys)) :
    (owner t).left+ys.length = (owner c).left := by
  induction xs generalizing c ys with
  | nil => cases got;rfl
  | cons b bs ih =>
    rw [Driver.feed] at got
    obtain ⟨⟨_,_⟩,one,more⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨⟨_,_⟩,rest,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    have first := (step_charge one).1
    have next := ih rest
    dsimp only at first
    rw [List.length_append];omega

theorem pull_charge {c t : Cursor} {xs ys rest : Bytes}
    (got : pull p c xs = some (t,ys,rest)) :
    (owner t).left+ys.length = (owner c).left ∧ ys.length ≤ 131072 := by
  obtain ⟨_,_,_,_,pre⟩ := Driver.progress_pull got
  exact ⟨feed_charge pre,Driver.pull_limit (fun _ _ _ _ hit => (step_charge hit).2) got⟩

theorem packet_charge {c t : Cursor} {xs ys : Bytes}
    (got : packet p c xs = some (t,ys)) :
    (owner t).left+ys.length = (owner c).left := by
  rw [packet,Driver.packet_eq] at got
  exact feed_charge got

end RCompress.Zstd.Incremental
