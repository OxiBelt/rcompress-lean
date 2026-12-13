import RCompress.Pipeline.MicroStream

namespace RCompress.Brotli.Micro
open Rolling

inductive Response (k : Nat) where
  | failed
  | parked (done : Cursor k)
  | deliver (x : Bundle) (next : Unit → Cursor k)

variable {k q : Nat}

/-- The IO client calls beginPacket once, follows deliveries until
    parked, emits the remaining array, then drains the parked cursor. -/
def beginPacket (c : Cursor k) (xs : Bytes) := post c xs

def poll (q : Nat) (c : Cursor k) : Response k :=
  match h : pull q c with
  | .bad | .move .. => .failed
  | .stop u r =>
    match (Cursor.mk u r (stopped h)).clip with
    | none => .failed
    | some done => .parked done
  | .emit x next r => .deliver x (fun _ => ⟨next (),r,(sent_out h).1⟩)

def interpret (q : Nat) (out : LZ.Buffer) : Response k → Option (Sink k)
  | .failed => none
  | .parked c => some ⟨(finalPart c.node).send q 0 out,c.drain⟩
  | .deliver data next => collect q (next ()) (data.send q 0 out)

theorem drives (q : Nat) (c : Cursor k) (out : LZ.Buffer) :
    interpret q out (poll q c) = collect q c out := by
  rw [poll,collect]
  split <;> split <;> simp only [settle,interpret] <;> grind

theorem decreases {c : Cursor k} {x : Bundle} {next : Unit → Cursor k}
    (hit : poll q c = .deliver x next) :
    q ≤ x.size ∧ Drops (score k (next ()).node (next ()).suffix) (score k c.node c.suffix) := by
  rw [poll] at hit
  split at hit
  · contradiction
  · contradiction
  · split at hit <;> contradiction
  next got =>
    cases hit
    exact ⟨(sent_out got).2.2,(sent_out got).2.1⟩

end RCompress.Brotli.Micro
