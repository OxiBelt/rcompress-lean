import RCompress.Formats.Zstd.ProjectionExact

namespace RCompress.Zstd.Compact
open Seq.Count Retarget.Archive

variable {fs : List Frame} {xs ys : Bytes} {p : Rule} {upper fuel : Nat}

theorem length_bound (ok : Series fs xs) (got : project p xs = some ys) :
    ys.length ≤ xs.length ∧ xs.length ≤ ys.length+3*(fs.map changed).sum := by
  obtain ⟨_,eq,_,_,bound⟩ := ready ok (sound got).1 p
  rw [got] at eq
  cases eq
  exact bound

theorem fixed_head {f : Frame} (spec : FrameSpec (lower p f) xs) (tail : Bytes) :
    emit p (lower p f) (xs++tail) = xs := by
  cases f with
  | skip tag payload => exact keep_skip spec tail
  | standard h bs cs =>
    cases spec with
    | @standard _ _ _ head data tr hdr wire last =>
      have pre : original (head++data++tr++tail) = head := by
        simp only [List.append_assoc,original_eq hdr]
      have norm : (bs.map (patch p)).map (patch p) = bs.map (patch p) := by
        rw [List.map_map];exact List.map_congr_left (fun _ _ => stable ..)
      rw [lower,emit,pre,end_field last,norm,← stream_shape wire]

theorem same (ok : Series (fs.map (lower p)) xs) (bound : xs.length ≤ upper)
    (enough : fs.length ≤ fuel) : sweep p upper fuel xs = some xs := by
  induction fs generalizing xs fuel with
  | nil => cases ok;cases fuel <;> simp [sweep]
  | cons f fs ih =>
    cases ok with
    | @cons _ _ head rest original tail =>
      cases fuel with
      | zero => contradiction
      | succ n =>
        have le : rest.length ≤ upper := by rw [List.length_append] at bound;omega
        have ne : head++rest ≠ [] := List.ne_nil_of_length_pos (by
          rw [List.length_append]
          have := original.progress
          omega)
        have finish := ih tail le (Nat.le_of_succ_le_succ enough)
        simp [sweep,ne,readWith_eq bound,original.read,finish,fixed_head original]

theorem idempotent (hit : project p xs = some ys) : project p ys = some ys := by
  obtain ⟨ne,fs,wire⟩ := sound hit
  obtain ⟨_,got,nonempty,ok,_⟩ := ready wire ne p
  rw [hit] at got
  cases got
  have len := ok.count
  rw [List.length_map] at len
  rw [project,ite_eq_right nonempty]
  exact same ok (Nat.le_refl _) (by omega)

end RCompress.Zstd.Compact
