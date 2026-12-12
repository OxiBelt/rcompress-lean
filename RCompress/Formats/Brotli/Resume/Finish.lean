import RCompress.Formats.Brotli.Resume.Feed

namespace RCompress.Brotli.Resume
open Wire

def EndFill (r : Bits) := r.length < 8 ∧ r = List.replicate r.length false

instance (r : Bits) : Decidable (EndFill r) := by unfold EndFill;infer_instance

def Cursor.finish (c : Cursor) : Option Bytes :=
  match c.stage with
  | .done h => if EndFill c.suffix then some h.bytes.toList else none
  | _ => none

def decode (ctx : ContextTables) (src : Sources) (ext : Bool) (k : Nat) (xs : Bytes) :=
  ((start ctx src ext).feed k xs).finish

variable {ctx : ContextTables} {src : Sources} {ext : Bool} {k : Nat} {xs out : Bytes}

theorem end_iff {c : Cursor} : c.finish = some out ↔
    ∃ h r, c = ⟨.done h,r⟩ ∧ EndFill r ∧ out = h.bytes.toList := by
  constructor
  · intro got
    rw [Cursor.finish] at got
    split at got
    next h eq =>
      split at got
      next ok =>
        cases got
        exact ⟨_,_,by rw [← eq],ok,rfl⟩
      next => contradiction
    next => contradiction
  · rintro ⟨_,_,rfl,ok,rfl⟩
    exact ite_eq_left ok

theorem decode_iff : decode ctx src ext k xs = some out ↔
    out.length ≤ k ∧ Stream ctx src ext xs out := by
  have aligned : (0+(unpack xs).length)%8 = 0 := by simp
  have finish (h : History) (r : Bits) :=
    finished_iff (h := h) (rest := r)
      (s := Stage.start ctx src ext) (k := k) (Nat.zero_le _) aligned
  rw [decode,end_iff,stream_iff]
  constructor
  · rintro ⟨h,r,eq,⟨lt,zero⟩,rfl⟩
    obtain ⟨bound,front,run,raw⟩ := (finish h r).mp eq
    have len := congrArg List.length raw
    rw [unpack_length,List.length_append] at len
    exact ⟨by simpa using bound,_,_,run,rfl,by
      rw [align,show padding front.length = r.length by unfold padding;omega,← zero,raw]⟩
  · rintro ⟨budget,h,bits,run,rfl,word⟩
    let r := List.replicate (padding bits.length) false
    have len : r.length = padding bits.length := List.length_replicate
    exact ⟨h,r,(finish h r).mpr ⟨by simpa using budget,_,run,word⟩,
      ⟨by rw [len];exact Nat.mod_lt _ (by decide),by rw [len]⟩,rfl⟩

theorem decode_eq (ctx : ContextTables) (src : Sources) (ext : Bool) (k : Nat) (xs : Bytes) :
    decode ctx src ext k xs = Brotli.decode ctx src ext k xs := by
  apply Option.ext
  intro out
  rw [decode_iff,Brotli.decode_iff]

theorem interrupted (ctx : ContextTables) (src : Sources) (ext : Bool) (k : Nat)
    (a : Bytes) (parts : List Bytes) :
    (((start ctx src ext).feed k a).chunks k parts).finish =
      Brotli.decode ctx src ext k (a ++ parts.flatten) := by
  rw [Cursor.splits]
  exact decode_eq ..

end RCompress.Brotli.Resume
