import RCompress.Formats.Zstd.Report.ZstdReplay
import RCompress.Formats.Zstd.Report.ZstdStart

namespace RCompress.Zstd.Report
open Wire Incremental
open LZ (Buffer)

def produce (k : Nat) (ss : Session) (b : Block) : Result (State × Bytes) := do
  let (ys,t) ← expand ss.src ss.tracks ss.ring ss.position k b
  if ys.size ≤ min k 131072 then
    let next ← require (.length (ss.header.content.getD 0) (ss.position+ys.size))
      (advance ss b.last ys t)
    return (⟨k-ys.size,next⟩,ys.toList)
  else .error (exceeded k 131072 ys.size)

theorem produce_eq (k : Nat) (ss : Session) (b : Block) :
    (produce k ss b).toOption = Incremental.produce k ss b := by
  rw [produce,bind,expand_eq,Incremental.produce]
  cases SplitReplay.buffered ss.src ss.tracks ss.ring ss.position k b with
  | none => rfl
  | some pair =>
    cases pair
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    split
    · rw [bind,erased];rfl
    · rfl

theorem wrongSize (ss : Session) (last : Bool) (ys : Buffer) (t : Tracks) :
    advance ss last ys t = none ↔ last = true ∧
      ∃ n, ss.header.content = some n ∧ n ≠ ss.position+ys.size := by
  dsimp only [advance,close]
  cases last <;> cases ss.header.content <;>
    simp only [lengthOK,Option.some.injEq,reduceCtorEq,false_or,true_or,↓reduceIte] <;> grind

def verify (k expected actual : Nat) : Result (State × Bytes) :=
  if actual = expected then .ok (⟨k,.frames true⟩,[]) else .error (.checksum expected actual)

theorem verify_eq (k expected actual : Nat) :
    (verify k expected actual).toOption = Incremental.verify k expected actual := by
  rw [verify,Incremental.verify];split <;> rfl

theorem wrongHash (k expected actual : Nat) :
    verify k expected actual = .error (.checksum expected actual) ↔ expected ≠ actual := by
  rw [verify];split <;> simp_all [eq_comm]

end RCompress.Zstd.Report
