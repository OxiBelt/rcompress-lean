import RCompress.Formats.Zstd.Catalogue.Relabel.RedirectSeries

namespace RCompress.Zstd.Catalogue.Relabel

def rewrite (p q : Policy) (f : Route) (xs : Bytes) :=
  if xs = [] then none else walk p q f xs.length (xs.length / 8) xs

variable {p q : Policy} {f : Route} {fs : List Frame} {fr : Frame} {xs ys : Bytes}

theorem full (ok : eligible p q f fr) (k : Nat) :
    decodeFrame p k fr = decodeFrame q k (move f fr) := by
  cases fr with
  | skip => rfl
  | standard h bs cs =>
    simp only [eligible,Bool.and_eq_true,decide_eq_true_eq,compatibleIff] at ok
    exact decoderEq ok.2 (iff_of_true ok.1.1.2 ok.1.2) _

theorem allFrames (ok : ∀ fr ∈ fs, eligible p q f fr) (k : Nat) :
    concatenate (decodeFrame p) k fs =
      concatenate (decodeFrame q) k (fs.map (move f)) := by
  induction fs generalizing k with
  | nil => rfl
  | cons fr fs ih =>
    obtain ⟨one,more⟩ := List.forall_mem_cons.mp ok
    simp only [List.map_cons,concatenate,full one,ih more]

theorem emits {ys : Bytes} (hit : rewrite p q f xs = some ys) :
    xs ≠ [] ∧ ys ≠ [] ∧ ∃ fs, Series fs xs ∧ Series (fs.map (move f)) ys ∧
      (∀ fr ∈ fs, eligible p q f fr) ∧ ys.length + fieldCost id fs ≤ xs.length + fieldCost f fs := by
  rw [rewrite] at hit
  split at hit
  · contradiction
  next ne =>
    obtain ⟨fs,src,ok⟩ := walkValid (Nat.le_refl _) hit
    have len := src.count
    obtain ⟨zs,got,wire,size⟩ := walkEq src (Nat.le_refl _) (fuel := xs.length/8) (by omega) ok
    cases Option.some.inj (got.symm.trans hit)
    refine ⟨ne,?_,fs,src,wire,ok,size⟩
    cases src with
    | empty => contradiction
    | cons =>
      have := wire.count
      rw [List.map_cons,List.length_cons] at this
      exact List.ne_nil_of_length_pos (by omega)

theorem roundTrip (hit : rewrite p q f xs = some ys) (k : Nat) :
    Zstd.decode p k xs = Zstd.decode q k ys := by
  obtain ⟨ne,nonempty,fs,src,dst,ok,_⟩ := emits hit
  simp only [Zstd.decode,ne,nonempty,↓reduceIte,series_iff.mpr src,series_iff.mpr dst,
    Option.bind_eq_bind,Option.bind_some]
  exact allFrames ok k

end RCompress.Zstd.Catalogue.Relabel
