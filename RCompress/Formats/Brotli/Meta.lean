import RCompress.Formats.Brotli.Header

namespace RCompress.Brotli
open Wire

inductive Payload (e : Environment) (pos : Nat) (h : History) : Kind → History → Bits → Prop where
  | empty : Payload e pos h .done h []
  | skip {n raw bits} : (alignedLiteral pos n).accepts raw bits →
      Payload e pos h (.metadata n) h bits
  | literals {n raw bits} : (alignedLiteral pos n).accepts raw bits →
      Payload e pos h (.raw n) (h.put raw) bits
  | commands {n result bits} : Compressed e h n result bits →
      Payload e pos h (.coded n) result bits

def readPayloadWith (exec : Execute) (e : Environment) (pos : Nat) (h : History) (kind : Kind)
    (bits : Bits) : Option (History × Bits) :=
  match kind with
  | .done => some (h,bits)
  | .metadata n => ((alignedLiteral pos n).run bits).map fun (_,r) => (h,r)
  | .raw n => ((alignedLiteral pos n).run bits).map fun (raw,r) => (h.put raw,r)
  | .coded n => compressedWith exec e h n bits

def readPayload (e : Environment) := readPayloadWith (issue e) e

variable {e : Environment} {pos k : Nat} {h result : History} {kind : Kind}
  {bits rest : Bits} {last : Bool}

theorem payload_iff : readPayload e pos h kind bits = some (result,rest) ↔
    ∃ front, Payload e pos h kind result front ∧ bits = front ++ rest := by
  constructor
  · intro got
    cases kind with
    | done => cases got; exact ⟨_,.empty,rfl⟩
    | metadata =>
      obtain ⟨⟨_,_⟩,r,eq⟩ := Option.map_eq_some_iff.mp got
      cases eq
      obtain ⟨_,data,rfl⟩ := (Grammar.run_iff ..).mp r
      exact ⟨_, .skip data,rfl⟩
    | raw =>
      obtain ⟨⟨_,_⟩,r,eq⟩ := Option.map_eq_some_iff.mp got
      cases eq
      obtain ⟨_,data,rfl⟩ := (Grammar.run_iff ..).mp r
      exact ⟨_,.literals data,rfl⟩
    | coded =>
      obtain ⟨_,commands,rfl⟩ := compressed_iff.mp got
      exact ⟨_,.commands commands,rfl⟩
  · rintro ⟨_,data,rfl⟩
    cases data with
    | empty => rfl
    | skip raw | literals raw => simp only [readPayload,readPayloadWith,Grammar.run_append _ raw,Option.map_some]
    | commands spec => exact compressed_iff.mpr ⟨_,spec,rfl⟩

inductive MetaBlock (e : Environment) (pos : Nat) (h : History) : Bool → History → Bits → Prop where
  | block {head a result b} : header.accepts head a →
    Payload e (pos+a.length) h head.kind result b →
    MetaBlock e pos h head.last result (a ++ b)

theorem MetaBlock.progress (spec : MetaBlock e pos h last result bits) : 0 < bits.length := by
  cases spec with
  | block hd _ => rw [List.length_append];have := header_progress hd;omega

theorem Payload.size {head : Header} (spec : Payload e pos h head.kind result bits) :
    result.bytes.size = h.bytes.size + head.size := by
  obtain ⟨last,kind⟩ := head
  cases spec with
  | empty | skip => rfl
  | @literals n raw _ data =>
    have len : raw.length = n := data.1
    simp [History.put,len,Header.size]
  | commands c => exact c.size

theorem MetaBlock.grows (spec : MetaBlock e pos h last result bits) :
    h.bytes.size ≤ result.bytes.size := by
  cases spec with
  | block _ p => rw [p.size]; omega

def readMetaWith (exec : Execute) (e : Environment) (pos : Nat) (h : History) (k : Nat) (bs : Bits) :
    Option (Bool × History × Bits) := do
  let (head,r) ← header.run bs
  if head.size ≤ k then
    let (out,rest) ← readPayloadWith exec e (pos+(bs.length-r.length)) h head.kind r
    return (head.last,out,rest)
  else none

def readMeta (e : Environment) := readMetaWith (issue e) e

theorem meta_iff : readMeta e pos h k bits = some (last,result,rest) ↔
    result.bytes.size ≤ h.bytes.size+k ∧
    ∃ front, MetaBlock e pos h last result front ∧ bits = front ++ rest := by
  constructor
  · intro got
    obtain ⟨⟨h',r⟩,hd,more⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨a,spec,rfl⟩ := (Grammar.run_iff ..).mp hd
    simp only [List.length_append,Nat.add_sub_cancel] at more
    split at more
    next limit =>
      obtain ⟨⟨_,_⟩,payload,done⟩ := Option.bind_eq_some_iff.mp more
      cases done
      obtain ⟨_,p,rfl⟩ := payload_iff.mp payload
      exact ⟨by rw [p.size]; omega,_,.block spec p,(List.append_assoc ..).symm⟩
    next => contradiction
  · rintro ⟨le,_,spec,rfl⟩
    cases spec with
    | @block head a res b hd p =>
      rw [p.size] at le
      have cap : head.size ≤ k := by omega
      have parse := (payload_iff (bits := b ++ rest) (rest := rest)).mpr ⟨_,p,rfl⟩
      unfold readPayload at parse
      simp only [readMeta,readMetaWith,List.append_assoc,Grammar.run_append _ hd,Option.bind_eq_bind,
        Option.bind_some,cap,↓reduceIte,List.length_append,Nat.add_sub_cancel,parse,Option.pure_def]

end RCompress.Brotli
