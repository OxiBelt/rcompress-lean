import RCompress.Formats.Deflate.InspectReplies
import RCompress.Formats.Deflate.InspectConcat

namespace RCompress.Deflate.Inspect

/-- Consume members independently and accumulate summaries in input
    order. Fuel is the same upper bound as the byte decoder's. -/
def many (refill k : Nat) : Nat → Bytes → Data → Option Data
  | 0, bs, acc => if bs = [] then some acc else none
  | n+1, bs, acc => do
    if bs = [] then return acc
    let (piece,tail) ← (member refill k bs).map shown
    many refill (k-piece.length) n tail (acc.plus piece)

theorem many_eq (refill k n : Nat) (bs prior : Bytes) :
    many refill k n bs (data prior) =
      (Gzip.readMany k n bs).map fun xs => data (prior++xs) := by
  induction n generalizing k bs prior with
  | zero => cases bs <;> simp [Gzip.readMany,many]
  | succ n ih =>
    rw [Gzip.readMany,many]
    split
    next => simp
    next =>
      rw [member_eq]
      cases Gzip.readMember k bs with
      | none => rfl
      | some pair =>
        obtain ⟨xs,tail⟩ := pair
        simp only [observe,Option.map_some,Option.bind_eq_bind,Option.bind_some,adds]
        rw [ih]
        change ((Gzip.readMany (k-xs.length) n tail).map _) = _
        cases Gzip.readMany (k-xs.length) n tail <;> simp

def gzip (refill k : Nat) (bs : Bytes) :=
  if bs = [] then none else many refill k (bs.length/18) bs (data [])

theorem gzip_file (refill k : Nat) (bs : Bytes) :
    gzip refill k bs = (Gzip.decode k bs).map data := by
  rw [gzip,Gzip.decode]
  split
  next => rfl
  next => simpa using many_eq refill k (bs.length/18) bs []

end RCompress.Deflate.Inspect
