import RCompress.Formats.Deflate.LiveBody
import RCompress.Formats.Deflate.Stored

namespace RCompress.Deflate.Live
open Wire

structure Counts where
  bits : Bits
  sized : bits.length = 14

inductive Entry where
  | stored (last : Bool) (n : Nat)
  | static (last : Bool)
  | fields (last : Bool) (counts : Counts)

/-- Read enough of a dynamic header to leave at most 19 three-bit
    fields for the next transition. -/
inductive Begins (pos : Nat) : Entry → Bits → Prop where
  | plain {last ignored len check n inv} :
    ignored.length = padding (pos+3) → Field 16 n len → Field 16 inv check → n+inv = 65535 →
    Begins pos (.stored last n) (last::false::false::(ignored++len++check))
  | fixed (last) : Begins pos (.static last) [last,true,false]
  | counts (last) (c : Counts) : Begins pos (.fields last c) (last::false::true::c.bits)

def head (pos : Nat) : Reader Entry
  | last::false::false::bs => do
    let pad := padding (pos+3)
    if (bs.take pad).length = pad then
      let (n,more) ← readLow 16 (bs.drop pad)
      let (inv,tail) ← readLow 16 more
      if n+inv = 65535 then some (.stored last n,tail) else none
    else none
  | last::true::false::tail => some (.static last,tail)
  | last::false::true::bs =>
    if h : (bs.take 14).length = 14 then some (.fields last ⟨bs.take 14,h⟩,bs.drop 14)
    else none
  | _ => none

variable {pos : Nat} {e : Entry} {bs tail : Bits}

theorem Begins.bound (ok : Begins pos e bs) : 0 < bs.length ∧ bs.length ≤ 35+padding (pos+3) := by
  cases ok with
  | plain pad a b _ =>
    simp only [List.length_cons,List.length_append,pad,a.1,b.1];omega
  | fixed => simp;omega
  | counts _ c => simp [c.sized];omega

theorem Begins.read (ok : Begins pos e bs) (tail : Bits) :
    head pos (bs++tail) = some (e,tail) := by
  cases ok with
  | plain pad a b eq =>
    obtain ⟨ha,rfl⟩ := field_iff.mp a
    obtain ⟨hb,rfl⟩ := field_iff.mp b
    simp only [List.cons_append,head,← pad,List.append_assoc,List.take_left,List.drop_left,
      ↓reduceIte,readLow_emit ha,readLow_emit hb,Option.bind_eq_bind,Option.bind_some,eq]
  | fixed => rfl
  | counts last c =>
    simp only [List.cons_append,head]
    have a : (c.bits++tail).take 14 = c.bits := List.take_left' c.sized
    have b : (c.bits++tail).drop 14 = tail := by rw [← c.sized,List.drop_left]
    simp [a,b,c.sized]

theorem head_exact (pos : Nat) : Exact (head pos) (Begins pos) := by
  intro bs e tail
  constructor
  · intro hit
    rw [head.eq_def] at hit
    split at hit
    next last raw =>
      dsimp only at hit
      split at hit
      next pad =>
        obtain ⟨⟨n,m⟩,first,next⟩ := Option.bind_eq_some_iff.mp hit
        obtain ⟨⟨inv,r⟩,second,done⟩ := Option.bind_eq_some_iff.mp next
        dsimp only at second done
        split at done
        next sum =>
          cases done
          obtain ⟨l,len,a⟩ := (readLow_exact ..).mp first
          obtain ⟨c,inv,b⟩ := (readLow_exact ..).mp second
          have eq := List.take_append_drop (padding (pos+3)) raw
          rw [a,b] at eq
          exact ⟨_,.plain pad len inv sum,by simp only [List.cons_append,List.append_assoc,eq]⟩
        next => contradiction
      next => contradiction
    next last r => cases hit;exact ⟨_,.fixed _,rfl⟩
    next last r =>
      split at hit
      next sized =>
        cases hit
        exact ⟨_,.counts _ _,by simp⟩
      next => contradiction
    next => contradiction
  · rintro ⟨front,ok,rfl⟩
    exact ok.read _

end RCompress.Deflate.Live
