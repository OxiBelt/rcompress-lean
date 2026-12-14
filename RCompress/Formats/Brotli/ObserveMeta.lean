import RCompress.Formats.Brotli.ObserveBody
import RCompress.Formats.Brotli.TrackedSequence

namespace RCompress.Brotli.Observe
open Wire Resize
variable {σ : Type} (push : σ → Site → σ)

def payload (e : Environment) (pos : Nat) (h : History) (kind : Kind) (bs : Bits)
    (v : σ) : Option (Sample σ) :=
  match kind with
  | .coded n => coded push e h n bs v
  | other => (readPayload e pos h other bs).map fun (out,r) => ⟨out,r,v⟩

structure Block (σ : Type) where
  last : Bool
  seen : Sample σ
  mark : Option Nat

def block (e : Environment) (p : Nat) (h : History) (k : Nat) (bs : Bits)
    (v : σ) : Option (Block σ) := do
  let (tag,r) ← Brotli.header.run bs
  if tag.size ≤ k then
    let len := bs.length-r.length
    let seen ← payload push e (p+len) h tag.kind r v
    return ⟨tag.last,seen,FirstPad.shift len (alignedKind tag.kind)⟩
  else none

variable {e : Environment} {p k : Nat} {h out : History} {kind : Kind} {bits : Bits}
  {ss : List Site} {last : Bool} {mark : Option Nat}

theorem payload_eq (e : Environment) (p : Nat) (h : History) (kind : Kind)
    (bits : Bits) (v : σ) :
    (payload push e p h kind bits v).map Sample.forget = readPayload e p h kind bits := by
  cases kind with
  | coded n => exact forget push e h n bits v
  | _ =>
    unfold payload
    dsimp only
    cases readPayload e p h _ bits <;> rfl

theorem read_payload (yes : Content e p h kind out bits ss) (rest : Bits) (v : σ) :
    payload push e p h kind (bits ++ rest) v = some ⟨out,rest,ss.foldl push v⟩ := by
  cases yes with
  | empty => rfl
  | skip ok | literals ok =>
    simp only [payload,readPayload,readPayloadWith,Grammar.run_append _ ok,Option.map_some,List.foldl_nil]
  | commands ok => exact read_coded push ok _ _

theorem block_eq (e : Environment) (p : Nat) (h : History) (k : Nat) (bits : Bits) (v : σ) :
    (block push e p h k bits v).map (fun b => (b.last,b.seen.forget)) = readMeta e p h k bits := by
  rw [block,readMeta,readMetaWith]
  simp only [Option.bind_eq_bind,Option.map_bind,Function.comp_def]
  cases Brotli.header.run bits with
  | none => rfl
  | some pair =>
    obtain ⟨tag,r⟩ := pair
    simp only [Option.bind_some]
    split
    next =>
      have seen := payload_eq push e (p+(bits.length-r.length)) h tag.kind r v
      unfold readPayload at seen
      rw [← seen]
      cases payload push e (p+(bits.length-r.length)) h tag.kind r v <;> rfl
    next => rfl

theorem read_block (yes : Piece e p h last out bits ss mark)
    (credit : out.bytes.size ≤ h.bytes.size+k) (rest : Bits) (v : σ) :
    block push e p h k (bits ++ rest) v = some ⟨last,⟨out,rest,ss.foldl push v⟩,mark⟩ := by
  cases yes with
  | @block head a _ _ _ tag body =>
    have len := Payload.size (head := head) body.erase
    have small : head.size ≤ k := by omega
    simp only [block,List.append_assoc,Grammar.run_append _ tag,Option.bind_eq_bind,Option.bind_some,
      small,↓reduceIte,List.length_append,Nat.add_sub_cancel,read_payload push body,Option.pure_def]

end RCompress.Brotli.Observe
