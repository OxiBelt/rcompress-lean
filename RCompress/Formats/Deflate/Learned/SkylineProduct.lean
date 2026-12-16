import RCompress.Formats.Deflate.Learned.SkylineCachedSolver

namespace RCompress.Deflate.Learned.Skyline.Schedule
open LZ Wave Wave.Joint

variable {b : Model} {r : Request} {p : Price} {x : Entry} {m : Method}

theorem bit_optimal (wide : 0 < r.width) (deep : r.work.Full) :
    p ∈ (cached b r m).map Solution.price ↔
      Project.Minimal (BitPrice b r r.work.domain) p := by
  rw [paired,global wide deep,reference]

theorem byte_optimal (wide : 0 < r.width) (deep : r.work.Full) :
    p ∈ (project (cached b r m)).map bytePrice ↔
      Project.Minimal (BytePrice b r r.work.domain) p := by
  rw [paired,bytes wide deep,oracle_byte]

theorem read_back (wide : 0 < r.width) (hit : x ∈ cached b r m)
    {credit : Nat} (fit : r.source.length ≤ credit) (tail : Bytes) :
    readStream .complete 32768 r.history credit (b.raw x.tokens ++ tail) = some (r.source,tail) ∧
    (b.raw x.tokens).length = (bytePrice x).1 := by
  have spell := witness r.sound wide (result b wide m) hit
  exact ⟨spell.decode fit tail,spell.size.2⟩

theorem replay (wide : 0 < r.width) (hit : x ∈ cached b r m)
    {α : Type} (send : α → UInt8 → α) (s : α) :
    x.replay send r.width r.work.cap r.history s = some (r.source.foldl send s) ∧
    (x.tasks r.width r.work.cap).length = x.price.2 := by
  have proof := (result b wide m).valid x hit
  exact ⟨x.output send s proof (r.sound _ proof.1.1),proof.2.2.2.2.2⟩

end RCompress.Deflate.Learned.Skyline.Schedule
