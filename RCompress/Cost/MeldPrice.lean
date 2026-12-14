import RCompress.Cost.JoinRange
import RCompress.Cost.MeldMinimum

namespace RCompress.Deflate.Collect
open Wire Splice

variable {f : Entry} {fs : List Entry} {x a : Bytes}

theorem Verified.price (ok : Verified f x a) :
    f.raw.length = Splice.price f.segments := by
  obtain ⟨_,_,valid,_⟩ := ok.payload
  exact valid.length

theorem Series.interval (ok : Series fs x a) :
    (raw fs).length ≤ bytes fs ∧ bytes fs ≤ (raw fs).length + (fs.length-1) := by
  have spec : price (rawParts fs) ≤ bytes fs ∧
      bytes fs ≤ price (rawParts fs) + (fs.length-1) := by
    induction ok with
    | empty => simp [bytes,rawParts,price,pack_length,encode]
    | @cons f fs x y a b first next ih =>
      have eq : bytes (f::fs) = price f.segments + bytes fs := by
        rw [bytes,List.map_cons,List.sum_cons,first.price];rfl
      rw [show rawParts (f::fs) = f.segments++rawParts fs from rfl,eq,List.length_cons]
      cases fs with
      | nil => simp [rawParts,bytes]
      | cons g gs =>
        have le := joined f.segments (rawParts (g::gs))
        rw [List.length_cons] at ih ⊢
        split at le <;> omega
  rw [raw,written]
  exact spec

theorem Series.raw (ok : Series fs x a) (live : a ≠ []) :
    Encoded fs x (raw fs) := by
  apply ok.direct.encoded
  cases ok with
  | empty => contradiction
  | cons first _ =>
    have := (atom first).1
    simp [rawParts,this]

theorem saving (ok : Series fs x a) (live : a ≠ []) (level : Nat) :
    (gzip fs (raw fs)).length + 18*(fs.length-1) ≤ a.length ∧
    (zlib level fs (raw fs)).length + 18*(fs.length-1)+12 ≤ a.length := by
  rw [gzip_size,zlib_size]
  have nonempty := List.length_pos_iff.mpr (ok.nonempty live)
  have := ok.cost
  have := ok.interval
  omega

theorem Series.total (ok : Series fs x a) : Align.volume (chunks fs) = bytes fs := by
  induction ok with
  | empty => rfl
  | cons first _ ih =>
    simp only [Align.volume,chunks,bytes,List.map_cons,List.sum_cons,first.price] at ih ⊢
    rw [ih]

theorem zeroStart {cs : List Align.Chunk} {out : List Piece} {v : Align.Bill}
    (plan : Align.Plan .complete Align.compact 0 cs out v) :
    ceiling v.finish ≤ Align.volume cs + 5*(cs.length-1) := by
  cases plan with
  | finish _ mode =>
    change _ = [] at mode
    subst_vars
    simp [Align.volume,ceiling]
  | @step _ pad c cs suffix v _ chosen tail =>
    have nil : pad = [] := by
      change ∃ a ∈ Align.menu 0, pad = Align.pieces 0 a at chosen
      simpa [Align.menu,Align.pieces] using chosen
    subst pad
    have part := tail.range.2.1
    have e : ceiling (Align.endAt 0 c.data) = Splice.price c.data := (Splice.start _).symm
    rw [Align.empty,e] at part
    simp only [Align.volume,List.map_cons,List.sum_cons,Align.Bill.pay,List.length_cons,
      Nat.add_sub_cancel]
    exact part

theorem everyRoute {q : Align.Quote} (ok : Series fs x a) (live : a ≠ [])
    (mem : q ∈ Align.routes (chunks fs)) :
    (raw fs).length + q.score.blocks ≤ q.score.bytes ∧
      q.score.bytes + 18 + 13*(fs.length-1) ≤ a.length := by
  obtain ⟨ps,v,hit,eq⟩ := Align.realize mem
  have plan := Align.checked .complete hit
  have nz := List.length_pos_iff.mpr (ok.nonempty live)
  have ne : chunks fs ≠ [] := by simp [chunks,ok.nonempty live]
  have left := minimal plan
  have len := (plan.raw ok.chunked ne).2
  have range := zeroStart plan
  rw [ok.total,chunks,List.length_map] at range
  have add := ok.cost
  simp only [eq,Align.metric,Nat.zero_div,Nat.sub_zero]
  omega

end RCompress.Deflate.Collect
