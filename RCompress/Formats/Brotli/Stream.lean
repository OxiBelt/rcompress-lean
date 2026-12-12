import RCompress.Formats.Brotli.Meta

namespace RCompress.Brotli
open Wire

inductive Sequence (e : Environment) : Nat → History → History → Bits → Prop where
  | last {pos h out bits} : MetaBlock e pos h true out bits → Sequence e pos h out bits
  | more {pos h mid out a b} : MetaBlock e pos h false mid a →
    Sequence e (pos+a.length) mid out b → Sequence e pos h out (a ++ b)

def blocksWith (exec : Execute) (e : Environment) (pos : Nat) (h : History) (k : Nat) : Nat → Reader History
  | 0, _ => none
  | fuel+1, bits => do
    let (last,next,r) ← readMetaWith exec e pos h k bits
    if last then return (next,r)
    blocksWith exec e (pos + (bits.length-r.length)) next (k-(next.bytes.size-h.bytes.size)) fuel r

def blocks (e : Environment) := blocksWith (issue e) e

variable {e : Environment} {pos k fuel : Nat} {h result : History} {bits rest : Bits}

theorem Sequence.grows (ok : Sequence e pos h result bits) : h.bytes.size ≤ result.bytes.size := by
  induction ok with
  | last spec => exact spec.grows
  | more a _ ih => exact Nat.le_trans a.grows ih

theorem blocks_sound (got : blocks e pos h k fuel bits = some (result,rest)) :
    result.bytes.size ≤ h.bytes.size + k ∧ ∃ data, Sequence e pos h result data ∧ bits = data ++ rest := by
  induction fuel generalizing pos h k bits with
  | zero => contradiction
  | succ fuel ih =>
    rw [blocks,blocksWith] at got
    obtain ⟨⟨last,mid,r⟩,first,more⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨bound,a,spec,rfl⟩ := meta_iff.mp first
    cases last with
    | true =>
      simp only [↓reduceIte,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at more
      obtain ⟨rfl,rfl⟩ := more
      exact ⟨bound,_,.last spec,rfl⟩
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte,List.length_append,Nat.add_sub_cancel] at more
      obtain ⟨size,b,tail,rfl⟩ := ih more
      have := spec.grows
      exact ⟨by omega,_,.more spec tail,(List.append_assoc ..).symm⟩

theorem Sequence.read (spec : Sequence e pos h result bits)
    (budget : result.bytes.size ≤ h.bytes.size + k) (enough : bits.length ≤ fuel)
    (rest : Bits) : blocks e pos h k fuel (bits ++ rest) = some (result,rest) := by
  induction spec generalizing k fuel with
  | @last pos h out a step =>
    have := step.progress
    cases fuel with
    | zero => omega
    | succ f =>
      have first := (meta_iff (bits := a ++ rest) (rest := rest)).mpr ⟨budget,a,step,rfl⟩
      unfold readMeta at first
      rw [blocks,blocksWith,first]
      rfl
  | @more pos h mid out a b first tail ih =>
    have pos := first.progress
    have up := first.grows
    have le := tail.grows
    rw [List.length_append] at enough
    cases fuel with
    | zero => omega
    | succ f =>
      have start := (meta_iff (bits := a ++ (b ++ rest)) (rest := b ++ rest)
        (k := k)).mpr ⟨by omega,a,first,rfl⟩
      unfold readMeta at start
      rw [List.append_assoc,blocks,blocksWith,start]
      simp only [Option.bind_eq_bind,Option.bind_some,Bool.false_eq_true,↓reduceIte,
        List.length_append,Nat.add_sub_cancel]
      exact ih (by omega) (by omega)

def environment (ctx : ContextTables) (d : Sources) (w : Window) : Environment :=
  ⟨ctx,d,w.size,w.large⟩

/-- Full bit grammar and mandatory zero fill at the end of the stream. -/
def Stream (ctx : ContextTables) (d : Sources) (shared : Bool) (xs out : Bytes) : Prop :=
  ∃ w a b h, (window shared).accepts w a ∧
    Sequence (environment ctx d w) a.length {} h b ∧ out = h.bytes.toList ∧
    unpack xs = align (a ++ b)

def decodeWith (make : Environment → Execute) (ctx : ContextTables) (d : Sources) (shared : Bool) (limit : Nat)
    (xs : Bytes) : Option Bytes := do
  let (w,bs) ← (window shared).run (unpack xs)
  let e := environment ctx d w
  let (h,rest) ← blocksWith (make e) e (8*xs.length-bs.length) {} limit bs.length bs
  if rest.length < 8 ∧ rest = List.replicate rest.length false then some h.bytes.toList else none

def decode := decodeWith issue

theorem decode_iff {ctx : ContextTables} {d : Sources} {shared : Bool} {xs out : Bytes} :
    decode ctx d shared k xs = some out ↔ out.length ≤ k ∧ Stream ctx d shared xs out := by
  constructor
  · intro got
    obtain ⟨⟨w,bs⟩,head,more⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨⟨state,r⟩,body,endEq⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨a,wh,eq⟩ := (Grammar.run_iff ..).mp head
    have size := congrArg List.length eq
    rw [unpack_length,List.length_append] at size
    dsimp only at body endEq
    rw [show 8*xs.length - bs.length = a.length by omega] at body
    obtain ⟨bound,b,spec,split⟩ := blocks_sound body
    change state.bytes.size ≤ 0+k at bound
    split at endEq
    next fill =>
      cases endEq
      have lengths := congrArg List.length split
      rw [List.length_append] at lengths
      have pad : padding (a ++ b).length = r.length := by
        rw [padding,List.length_append]
        omega
      refine ⟨by simp;omega, w,a,b,state,wh,spec,rfl,?_⟩
      rw [align,pad,← fill.2,List.append_assoc,← split,eq]
    next => contradiction
  · rintro ⟨le,w,a,b,state,wh,spec,rfl,eq⟩
    rw [decode,decodeWith,eq,align,List.append_assoc]
    let pad := List.replicate (padding (a ++ b).length) false
    have count : 8*xs.length - (b ++ pad).length = a.length := by
      have size := congrArg List.length eq
      rw [unpack_length,align,List.length_append,List.length_append] at size
      unfold pad
      simp only [List.length_append]
      omega
    have budget : state.bytes.size ≤ ({} : History).bytes.size + k := by simpa using le
    have read := spec.read budget (fuel := (b ++ pad).length) (by simp) pad
    have plen : pad.length < 8 := by unfold pad;rw [List.length_replicate];exact Nat.mod_lt _ (by decide)
    have peq : pad = List.replicate pad.length false := by simp [pad]
    rw [Grammar.run_append _ wh]
    simp only [Option.bind_eq_bind,Option.bind_some]
    change (Option.bind (blocks _ (8*xs.length - (b ++ pad).length) _ _ (b ++ pad).length (b ++ pad))
      _) = _
    rw [count,read]
    simp only [Option.bind_some,plen,true_and,ite_eq_left peq]

def decompress (s : Standard) := decode s.context (ordinary s) false

end RCompress.Brotli
