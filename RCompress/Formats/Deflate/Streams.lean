import RCompress.Formats.Deflate.Blocks

/-!
A stream can stop before an arbitrary byte suffix. The final partial
byte's unused high bits are ignored. A strict one-stream helper insists
on an empty byte suffix.
-/
namespace RCompress.Deflate
open Wire LZ

inductive StreamBits (rule : Dynamic.Rule) (w : Nat) : Nat → Bytes → Bytes → Bits → Prop where
  | last {pos h out bs} : Block rule w pos h true out bs → StreamBits rule w pos h out bs
  | cons {pos h a b x y} : Block rule w pos h false a x →
    StreamBits rule w (pos+x.length) (h ++ a) b y →
    StreamBits rule w pos h (a ++ b) (x ++ y)

def decodeBits (rule : Dynamic.Rule) (w pos : Nat) (h : Bytes) (k : Nat) :
    Nat → Reader Bytes
  | 0, _ => none
  | fuel+1, bits => do
    let (last,a,r) ← readBlock rule w pos h k bits
    if last then return (a,r)
    let consumed := bits.length - r.length
    let (b,tail) ← decodeBits rule w (pos+consumed) (truncate w (h ++ a)) (k-a.length) fuel r
    return (a ++ b,tail)

variable {rule : Dynamic.Rule} {w pos k fuel : Nat} {h xs out suffix : Bytes} {bs tail : Bits}

theorem trim_append (w : Nat) (h a : Bytes) :
    truncate w (truncate w h ++ a) = truncate w (h ++ a) := retain_append ..

theorem decodeBits_sound (got : decodeBits rule w pos (truncate w h) k fuel bs = some (out,tail)) :
    out.length ≤ k ∧ ∃ front, StreamBits rule w pos h out front ∧ bs = front ++ tail := by
  induction fuel generalizing pos h k bs out with
  | zero => contradiction
  | succ fuel ih =>
    rw [decodeBits] at got
    obtain ⟨⟨last,a,r⟩,head,more⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨le,x,first,rfl⟩ := readBlock_sound head
    have first' := block_trim.mp first
    cases last with
    | true =>
      simp at more
      obtain ⟨rfl,rfl⟩ := more
      exact ⟨le,x,.last first',rfl⟩
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte,List.length_append,Nat.add_sub_cancel,
        trim_append] at more
      obtain ⟨⟨b,t⟩,run,eq⟩ := Option.bind_eq_some_iff.mp more
      cases eq
      obtain ⟨bound,y,spec,rfl⟩ := ih run
      exact ⟨by change (a ++ b).length ≤ k; rw [List.length_append]; omega,_,.cons first' spec,(List.append_assoc ..).symm⟩

theorem StreamBits.read (spec : StreamBits rule w pos h out bs)
    (le : out.length ≤ k) (enough : bs.length / 3 ≤ fuel) (tail : Bits) :
    decodeBits rule w pos (truncate w h) k fuel (bs ++ tail) = some (out,tail) := by
  induction spec generalizing k fuel with
  | last b =>
    have := b.progress
    cases fuel with
    | zero => omega
    | succ f =>
      rw [decodeBits,(block_trim.mpr b).read le]
      rfl
  | @cons pos h a b x y head _ ih =>
    rw [List.length_append] at enough le
    have := head.progress
    cases fuel with
    | zero => omega
    | succ f =>
      have first := (block_trim.mpr head).read (k := k) (by omega) (y ++ tail)
      have later := ih (k := k-a.length) (fuel := f) (by omega) (by omega)
      rw [List.append_assoc,decodeBits,first]
      simp only [Option.bind_eq_bind,Option.bind_some,Bool.false_eq_true,↓reduceIte,
        List.length_append,Nat.add_sub_cancel,trim_append,later,Option.pure_def]

def Stream (rule : Dynamic.Rule) (w : Nat) (h out xs : Bytes) : Prop :=
  ∃ data pad, StreamBits rule w 0 h out data ∧ pad.length < 8 ∧ unpack xs = data ++ pad

def readStream (rule : Dynamic.Rule) (w : Nat) (h : Bytes) (k : Nat) (xs : Bytes) :
    Option (Bytes × Bytes) := do
  let (out,r) ← decodeBits rule w 0 (truncate w h) k (8*xs.length/3) (unpack xs)
  return (out,byteTail r)

theorem stream_iff : readStream rule w h k xs = some (out,suffix) ↔
    out.length ≤ k ∧ ∃ front, Stream rule w h out front ∧ xs = front ++ suffix := by
  constructor
  · intro got
    obtain ⟨⟨_,r⟩,read,done⟩ := Option.bind_eq_some_iff.mp got
    cases done
    obtain ⟨bound,data,spec,eq⟩ := decodeBits_sound read
    obtain ⟨pad,short,back⟩ := byteTail_spec r
    rw [back,← List.append_assoc] at eq
    have len := congrArg List.length eq
    rw [unpack_length,List.length_append,unpack_length] at len
    have aligned : (data ++ pad).length % 8 = 0 := by omega
    refine ⟨bound,pack (data ++ pad),⟨data,pad,spec,short,?_⟩,?_⟩
    · rw [unpack_pack,align_already aligned]
    · apply unpack_injective
      rw [eq,unpack_append,unpack_pack,align_already aligned]
  · rintro ⟨bound,front,⟨data,pad,spec,short,eq⟩,rfl⟩
    have len := congrArg List.length eq
    rw [unpack_length,List.length_append] at len
    have fuel : data.length / 3 ≤ 8*(front ++ suffix).length / 3 := by
      rw [List.length_append]
      omega
    rw [readStream,unpack_append,eq,List.append_assoc,spec.read bound fuel]
    simp [byteTail_append short]

def inflate (k : Nat) (xs : Bytes) : Option Bytes := do
  let (out,tail) ← readStream .complete 32768 [] k xs
  if tail = [] then some out else none

theorem inflate_iff : inflate k xs = some out ↔
    out.length ≤ k ∧ Stream .complete 32768 [] out xs := by
  constructor
  · intro run
    obtain ⟨⟨y,rest⟩,stream,more⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨le,front,ok,rfl⟩ := stream_iff.mp stream
    dsimp only at more
    split at more
    next h => cases more; subst rest; rw [List.append_nil];exact ⟨le,ok⟩
    next => contradiction
  · rintro ⟨le,ok⟩
    have e : readStream .complete 32768 [] k xs = some (out,[]) :=
      stream_iff.mpr ⟨le,xs,ok,(List.append_nil _).symm⟩
    simp [inflate,e]

theorem StreamBits.pack (spec : StreamBits rule w 0 h out bs) :
    Stream rule w h out (Wire.pack bs) :=
  ⟨bs,List.replicate (padding bs.length) false,spec,
    by rw [List.length_replicate];exact Nat.mod_lt _ (by decide),unpack_pack _⟩

end RCompress.Deflate
