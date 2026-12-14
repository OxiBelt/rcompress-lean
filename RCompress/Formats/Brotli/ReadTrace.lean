import RCompress.Formats.Brotli.BrotliPatch

namespace RCompress.Brotli.Resize
open Wire

def payload (e : Environment) (pos : Nat) (h : History) (kind : Kind) (bs : Bits)
    (peak : Nat) : Option Observed :=
  match kind with
  | .coded n => coded e h n bs peak
  | other => (readPayload e pos h other bs).map fun (out,r) => ⟨out,r,peak⟩

structure BlockStep where
  last : Bool
  seen : Observed
  mark : Option Nat

def block (e : Environment) (p : Nat) (h : History) (k : Nat) (bs : Bits)
    (v : Nat) : Option BlockStep := do
  let (tag,r) ← Brotli.header.run bs
  if tag.size ≤ k then
    let len := bs.length-r.length
    let seen ← payload e (p+len) h tag.kind r v
    return ⟨tag.last,seen,FirstPad.shift len (alignedKind tag.kind)⟩
  else none

variable {e : Environment} {p k v : Nat} {h : History} {kind : Kind} {bits : Bits}
  {seen : Observed} {step : BlockStep}

theorem payload_eq (e : Environment) (p : Nat) (h : History) (kind : Kind)
    (bits : Bits) (v : Nat) :
    (payload e p h kind bits v).map Observed.forget = readPayload e p h kind bits := by
  cases kind with
  | coded n => exact forget e h n bits v
  | _ =>
    unfold payload
    dsimp only
    cases readPayload e p h _ bits <;> rfl

theorem payload_run (got : payload e p h kind bits v = some seen) :
    ∃ a ss, Content e p h kind seen.output a ss ∧
      bits = a ++ seen.rest ∧ seen.peak = max v (bound ss) := by
  cases kind with
  | coded n =>
    obtain ⟨a,ss,run,eq,size⟩ := trace_coded (e := e) (h := h) (k := n)
      (bits := bits) (peak := v) (seen := seen) got
    exact ⟨_,_,.commands run,eq,size⟩
  | _ =>
    unfold payload at got
    dsimp only at got
    obtain ⟨⟨y,r⟩,hit,done⟩ := Option.map_eq_some_iff.mp got
    obtain ⟨a,valid,split⟩ := payload_iff.mp hit
    subst seen
    cases valid <;> first
      | exact ⟨_,_,.empty,split,by simp [bound]⟩
      | exact ⟨_,_,.skip (by assumption),split,by simp [bound]⟩
      | exact ⟨_,_,.literals (by assumption),split,by simp [bound]⟩

theorem block_eq (e : Environment) (p : Nat) (h : History) (k : Nat) (bits : Bits) (v : Nat) :
    (block e p h k bits v).map (fun b => (b.last,b.seen.forget)) = readMeta e p h k bits := by
  rw [block,readMeta,readMetaWith]
  simp only [Option.bind_eq_bind,Option.map_bind,Function.comp_def]
  cases Brotli.header.run bits with
  | none => rfl
  | some pair =>
    obtain ⟨tag,r⟩ := pair
    simp only [Option.bind_some]
    split
    next =>
      have seen := payload_eq e (p+(bits.length-r.length)) h tag.kind r v
      unfold readPayload at seen
      rw [← seen]
      cases payload e (p+(bits.length-r.length)) h tag.kind r v <;> rfl
    next => rfl

theorem block_run (got : block e p h k bits v = some step) :
    ∃ a ss, Piece e p h step.last step.seen.output a ss step.mark ∧
      bits = a ++ step.seen.rest ∧ step.seen.peak = max v (bound ss) := by
  obtain ⟨⟨tag,r⟩,read,next⟩ := Option.bind_eq_some_iff.mp got
  dsimp only at next
  split at next
  next =>
    obtain ⟨z,body,done⟩ := Option.bind_eq_some_iff.mp next
    cases done
    obtain ⟨a,head,eq⟩ := (Grammar.run_iff ..).mp read
    obtain ⟨b,ss,content,more,measure⟩ := payload_run body
    have consumed : bits.length-r.length = a.length := by rw [eq,List.length_append]; omega
    rw [consumed] at content ⊢
    exact ⟨_,_,.block head content,by rw [eq,more,List.append_assoc],measure⟩
  next => contradiction

end RCompress.Brotli.Resize
