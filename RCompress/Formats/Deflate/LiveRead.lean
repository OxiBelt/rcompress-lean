import RCompress.Formats.Deflate.WirePath
import RCompress.Pipeline.TapeStream
import RCompress.Cost.Reached

namespace RCompress.Deflate.Live
open Wire LZ RCompress.Deflate.Dynamic

def tokens (rule : Rule) (limit : Nat) (xs : Bytes) :=
  Machine.Refill.Problem.measure ⟨parser rule,limit,initial,xs⟩

def expand (engine : Tape.Engine) (w : Nat) (h : Bytes) (k : Nat) (ts : List Token) :=
  let p := Fused.policy w
  match Tape.run engine p (Tape.init p.window h) k ts with
  | .error _ => none
  | .ok (out,_) => some out.out.toList

def parse (rule : Rule) (width : Nat) (engine : Tape.Engine)
    (w : Nat) (h : Bytes) (k : Nat) (xs : Bytes) : Option (Bytes × Bytes) :=
  match (tokens rule width xs).1 with
  | .done ts tail => (expand engine w h k ts).map (·,tail)
  | _ => none

variable {rule : Rule} {engine : Tape.Engine} {w k width : Nat} {h out xs tail : Bytes}
  {ts : List Token}

theorem token_iff : (tokens rule width xs).1 = .done ts tail ↔
    ∃ front pad, Path rule 0 .entry front ts ∧ pad.length < 8 ∧
      unpack xs = front ++ (pad ++ unpack tail) := by
  have same := Machine.Refill.Problem.measured
    ⟨parser rule,width,initial,xs⟩ (fits_parser rule) (ready_parser rule)
  rw [tokens,same.1,Machine.completed (ready_parser rule)]
  rfl

theorem expand_iff : expand engine w h k ts = some out ↔
    Expands (Fused.policy w) h ts out ∧ out.length ≤ k := by
  let p := Fused.policy w
  have valid := Tape.initial p.window h
  constructor
  · intro hit
    rw [expand] at hit
    split at hit
    · contradiction
    next result left full =>
      obtain ⟨part,ok,le,rfl,_⟩ := (Tape.run_iff valid).mp full
      cases hit
      rw [Tape.out_append]
      exact ⟨ok,le⟩
  · rintro ⟨ok,le⟩
    have hit : Tape.run engine p (Tape.init p.window h) k ts =
        .ok ((Tape.init p.window h).append out,k-out.length) :=
      (Tape.run_iff valid).mpr ⟨_,ok,le,rfl,rfl⟩
    rw [expand,hit]
    simp [Tape.out_append,Tape.init]

theorem parse_iff : parse rule width engine w h k xs = some (out,tail) ↔
    out.length ≤ k ∧ ∃ front, Stream rule w h out front ∧ xs = front++tail := by
  constructor
  · intro hit
    rw [parse] at hit
    split at hit
    next ts rest seen =>
      obtain ⟨data,body,eq⟩ := Option.map_eq_some_iff.mp hit
      cases eq
      obtain ⟨ok,le⟩ := expand_iff.mp body
      obtain ⟨front,pad,path,short,split⟩ := token_iff.mp seen
      have wire := path_stream _ _ _ _ _ path ok
      have len := congrArg List.length split
      rw [unpack_length,List.length_append,List.length_append,unpack_length] at len
      have full : (front++pad).length%8 = 0 := by rw [List.length_append];omega
      have packed : unpack (pack (front++pad)) = front++pad := by
        rw [unpack_pack,align_already full]
      exact ⟨le,_,⟨_,_,wire,short,packed⟩,unpack_injective (by rw [split,unpack_append,
        packed,List.append_assoc])⟩
    next => contradiction
  · rintro ⟨le,part,⟨front,pad,wire,short,eq⟩,rfl⟩
    obtain ⟨ts,path,ok⟩ := stream_path wire
    have got : (tokens rule width (part++tail)).1 = .done ts tail :=
      token_iff.mpr ⟨front,pad,path,short,by rw [unpack_append,eq,List.append_assoc]⟩
    rw [parse,got]
    dsimp only
    rw [expand_iff.mpr ⟨ok,le⟩];rfl

theorem same (rule : Rule) (width : Nat) (engine : Tape.Engine)
    (w : Nat) (h : Bytes) (k : Nat) (xs : Bytes) :
    parse rule width engine w h k xs = readStream rule w h k xs := by
  apply Option.ext
  rintro ⟨out,tail⟩
  rw [parse_iff,stream_iff]

def decode (width k : Nat) (xs : Bytes) : Option Bytes := do
  let (out,tail) ← parse .complete width Tape.splitEngine 32768 [] k xs
  if tail = [] then some out else none

theorem decode_eq (width k : Nat) (xs : Bytes) : decode width k xs = inflate k xs := by
  rw [decode,same];rfl

end RCompress.Deflate.Live
