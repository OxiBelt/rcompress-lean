import RCompress.Formats.Deflate.BoundaryFloor
import RCompress.Formats.Deflate.AliasGate

namespace RCompress.Deflate.Variant.Dual
open LZ Wire RCompress.Deflate.Dynamic Describe.Obligation

variable {ts : List Token}

theorem quiet (valid : Ready fixedLL fixedD ts) (plain : count258 ts = 0) :
    encode ts = strict ts := by
  have common (f : Bool) : Learn.book f ts = Training.train ts := by
    cases f with
    | false => rw [Learn.book,Learn.identity]
    | true => rw [Learn.book,Learn.same plain]
  have eq := total (Learn.trained valid)
  rw [plain,Nat.zero_mul,Nat.add_zero] at eq
  have same : (bytes ts).length = (strict ts).length := by
    simp only [bytes,strict,winner,trial,common,original,close,pack_length,List.length_cons,
      List.length_append,eq]
  simp [encode,switch,same]

def threshold (ts : List Token) (f : Bool) := refined (Learn.book f ts)

def reduced (ts : List Token) :=
  if count258 ts = 0 then strict ts else
    produce ts (task ts (threshold ts false) (threshold ts true))

theorem reduced_eq (valid : Ready fixedLL fixedD ts) : reduced ts = encode ts := by
  rw [reduced]
  split
  next none => exact (quiet valid none).symm
  next => exact run_eq valid (strengthened (fee ts false)) (strengthened (fee ts true))

end RCompress.Deflate.Variant.Dual
