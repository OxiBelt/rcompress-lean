import RCompress.Cost.SuffixFlow

namespace RCompress.Brotli.Micro.Split
open Wire Rolling

variable {k q : Nat} {c d : Cursor k}

theorem clipped (got : c.clip = some d) : d.suffix <:+ c.suffix := by
  obtain ⟨u,bs,live⟩ := c
  cases u with
  | inner => cases got;exact List.suffix_refl _
  | outer a =>
    let base := Rolling.Cursor.mk a bs (working live)
    change (Rolling.clip base).bind (lift k) = some d at got
    obtain ⟨z,cut,endAt⟩ := Option.bind_eq_some_iff.mp got
    rw [lift] at endAt
    split at endAt
    next =>
      cases endAt
      rw [Rolling.clip] at cut
      split at cut
      next =>
        dsimp only [base] at cut
        split at cut
        · cases cut;exact List.nil_suffix
        · contradiction
      next => cases cut;exact List.suffix_refl _
    next => contradiction

theorem collected {c : Cursor k} {out : LZ.Buffer} {z : Sink k}
    (hit : collect q c out = some z) : z.current.suffix <:+ c.suffix := by
  have ok : rest (pull q c) <:+ c.suffix := driveSuffix c.valid _ _
  rw [collect] at hit
  split at hit
  · contradiction
  · contradiction
  next u r go =>
    rw [go] at ok
    rw [settle] at hit
    obtain ⟨d,cut,endAt⟩ := Option.bind_eq_some_iff.mp hit
    cases endAt
    exact (clipped cut).trans ok
  next x next r go =>
    rw [go] at ok
    exact (collected hit).trans ok
termination_by score k c.node c.suffix
decreasing_by rename_i seen;exact (sent_out seen).2.1

theorem kept {out : LZ.Buffer} {z : Sink k}
    (hit : Capped.collect q c out = some z) : z.current.suffix <:+ c.suffix := by
  rw [Capped.collect_eq,Capped.filter.eq_def] at hit
  split at hit
  · contradiction
  next eq =>
    split at hit
    · cases hit;exact collected eq
    · contradiction

end RCompress.Brotli.Micro.Split
