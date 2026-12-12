import RCompress.Formats.Brotli.Resume.Steps

namespace RCompress.Brotli.Resume
open Wire

def Following (pos : Nat) (e : Environment) (h : History) (last : Bool) (out : History)
    (bits : Bits) :=
  if last then out = h ∧ bits = [] else Sequence e pos h out bits

def Future (pos : Nat) (state : Stage) (out : History) (bits : Bits) :=
  match state with
  | .start ctx src ext =>
    ∃ w a b, (window ext).accepts w a ∧ Sequence (environment ctx src w) (pos+a.length) {} out b ∧
      bits = a ++ b
  | .head e h => Sequence e pos h out bits
  | .payload e h last kind =>
    ∃ mid a b, Payload e pos h kind mid a ∧ Following (pos+a.length) e mid last out b ∧ bits = a ++ b
  | .body e h last c s k =>
    ∃ mid a b, Body e c s h k mid a ∧ Following (pos+a.length) e mid last out b ∧ bits = a ++ b
  | .done h => out = h ∧ bits = []

variable {pos n : Nat} {e : Environment} {c : Coding} {s : Categories} {h mid out : History}
  {stage next : Stage} {bits a b : Bits} {last ext : Bool} {kind : Kind}

theorem future_after : Future pos (after e h last) out bits ↔ Following pos e h last out bits := by
  cases last <;> exact Iff.rfl

theorem Step.restore (step : Step pos stage next a)
    (tail : Future (pos+a.length) next out b) : Future pos stage out (a ++ b) := by
  cases step with
  | init w => exact ⟨_,_,_,w,tail,rfl⟩
  | @head e h hd _ head =>
    obtain ⟨mid,x,y,payload,more,rfl⟩ := tail
    have block := MetaBlock.block head payload
    rw [← List.append_assoc]
    cases eq : hd.last with
    | false =>
      rw [eq] at block more
      exact Sequence.more block (by rw [List.length_append,← Nat.add_assoc]; exact more)
    | true =>
      rw [eq] at block more
      obtain ⟨rfl,rfl⟩ := more
      rw [List.append_nil]
      exact Sequence.last block
  | empty => exact ⟨_,_,_,.empty,future_after.mp tail,rfl⟩
  | skip ok => exact ⟨_,_,_,.skip ok,future_after.mp tail,rfl⟩
  | raw ok => exact ⟨_,_,_,.literals ok,future_after.mp tail,rfl⟩
  | codes code =>
    obtain ⟨_,x,y,body,more,rfl⟩ := tail
    refine ⟨_,_,_,.commands ⟨_,_,_,_,code,body,rfl⟩,?_,(List.append_assoc ..).symm⟩
    rwa [List.length_append,← Nat.add_assoc]
  | issue pos plan valid apply cap =>
    obtain ⟨_,_,_,body,more,rfl⟩ := tail
    refine ⟨_,_,_,.command pos plan valid apply cap body,?_,(List.append_assoc ..).symm⟩
    rwa [List.length_append,← Nat.add_assoc]
  | close ok => exact ⟨_,_,_,.endBlock ok,future_after.mp tail,rfl⟩

theorem Run.sound (spec : Run pos stage out bits) : Future pos stage out bits := by
  induction spec with
  | stop => exact ⟨rfl,rfl⟩
  | next step _ ih => exact step.restore ih

theorem body_run (body : Body e c s h n mid a)
    (later : Run (pos+a.length) (after e mid last) out b) :
    Run pos (.body e h last c s n) out (a ++ b) := by
  induction body generalizing pos with
  | endBlock ok => exact .next (.close ok) later
  | command p cmd valid action limit _ ih =>
    rw [List.append_assoc]
    rw [List.length_append,← Nat.add_assoc] at later
    exact .next (.issue p cmd valid action limit) (ih later)

theorem payload_run (payload : Payload e pos h kind mid a)
    (later : Run (pos+a.length) (after e mid last) out b) :
    Run pos (.payload e h last kind) out (a ++ b) := by
  cases payload with
  | empty => exact .next .empty later
  | skip ok => exact .next (.skip ok) later
  | literals ok => exact .next (.raw ok) later
  | commands spec =>
    obtain ⟨_,_,_,_,code,body,rfl⟩ := spec
    rw [List.append_assoc]
    rw [List.length_append,← Nat.add_assoc] at later
    exact .next (.codes code) (body_run body later)

theorem block_run (block : MetaBlock e pos h last mid a)
    (later : Run (pos+a.length) (after e mid last) out b) :
    Run pos (.head e h) out (a ++ b) := by
  cases block with
  | block head payload =>
    rw [List.append_assoc]
    rw [List.length_append,← Nat.add_assoc] at later
    exact .next (.head head) (payload_run payload later)

theorem sequence_run (seq : Sequence e pos h out bits) : Run pos (.head e h) out bits := by
  induction seq with
  | @last _ _ res _ step => simpa only [List.append_nil] using block_run step (b := []) (out := res) Run.stop
  | more step _ ih => exact block_run step ih

theorem suffix_run (suffix : Following pos e h last out bits) :
    Run pos (after e h last) out bits := by
  cases last with
  | false => exact sequence_run suffix
  | true => obtain ⟨rfl,rfl⟩ := suffix; exact .stop

theorem Future.complete (spec : Future pos stage out bits) : Run pos stage out bits := by
  cases stage with
  | start =>
    obtain ⟨_,_,_,w,seq,rfl⟩ := spec
    exact .next (.init w) (sequence_run seq)
  | head => exact sequence_run spec
  | payload =>
    obtain ⟨_,_,_,word,more,rfl⟩ := spec
    exact payload_run word (suffix_run more)
  | body =>
    obtain ⟨_,_,_,body,more,rfl⟩ := spec
    exact body_run body (suffix_run more)
  | done => obtain ⟨rfl,rfl⟩ := spec;exact .stop

theorem stream_iff {ctx : ContextTables} {src : Sources} {xs result : Bytes} :
    Stream ctx src ext xs result ↔
    ∃ h bits, Run 0 (.start ctx src ext) h bits ∧ result = h.bytes.toList ∧ unpack xs = align bits := by
  constructor
  · rintro ⟨_,a,b,h,w,seq,rfl,eq⟩
    exact ⟨_,_,.next (.init w) (sequence_run (by rw [Nat.zero_add];exact seq)),rfl,eq⟩
  · rintro ⟨_,_,run,rfl,eq⟩
    obtain ⟨_,_,_,w,seq,rfl⟩ := run.sound
    rw [Nat.zero_add] at seq
    exact ⟨_,_,_,_,w,seq,rfl,eq⟩

end RCompress.Brotli.Resume
