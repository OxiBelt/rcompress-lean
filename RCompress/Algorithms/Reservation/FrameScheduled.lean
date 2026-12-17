import RCompress.Algorithms.Reservation.FrameCursor

namespace RCompress.LZ.Reservation
namespace Scheduled
open Buffer

namespace Frames
open RCompress.Zstd RCompress.Zstd.SplitReplay

/-- Commit only when the next block can observe the history. -/
def run (src : Sources) (t : Tracks) (a : History) (written left : Nat) :
    List Block → Option (Bytes × Tracks)
  | [] => some ([],t)
  | b::rest => do
    let (data,t') ← buffered src t a.ring written left b
    if rest.isEmpty then return (data.toList,t')
    let (out,last) ← run src t' (Batch.push a data) (written+data.size) (left-data.size) rest
    return (data.toList++out,last)

variable {src : Sources} {limit k : Nat} {plan : List Nat}
    {a : History} {h : Bytes}

theorem runEq (ok : Live src limit plan a h k) (t : Tracks) (bs : List Block) :
    run src t a h.length k bs = blocks src.ctx t h k bs := by
  induction bs generalizing t a k h with
  | nil => rfl
  | cons b bs ih =>
    rw [run,blocks,ok.read]
    cases entry : part src.ctx t h k b with
    | none => rfl
    | some result =>
      obtain ⟨data,step⟩ := result
      have eq := ih (ok.advance entry) step
      rw [List.length_append] at eq
      cases bs with
      | nil => simp [blocks]
      | cons x xs =>
        simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,
          List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,List.size_toArray]
        rw [eq]

def payload (s : Strategy) (src : Sources) (t : Tracks) (limit : Nat) (bs : List Block) :=
  run src t (Buffer.create (s.plan (ceiling src limit))) 0 limit bs

theorem payloadEq (s : Strategy) (src : Sources) (t : Tracks) (limit : Nat) (bs : List Block) :
    payload s src t limit bs = blocks src.ctx t [] limit bs :=
  runEq (begin src s limit) t bs

end Frames

end Scheduled
end RCompress.LZ.Reservation
