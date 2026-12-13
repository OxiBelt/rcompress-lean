import RCompress.Pipeline.ZstdReportPacket

namespace RCompress.Zstd.Report
open Wire SplitReplay

/-- Independent evidence for each failed check after resolving a
    repeat history. The source size excludes unreachable dictionary
    bytes only in the separate access predicate. -/
inductive Reason (src : Sources) (d i n budget max spent : Nat) (q : Sequence) : Fault → Prop
  | sequence : ¬sized q → Reason src d i n budget max spent q .sequences
  | pool : n < q.literals → Reason src d i n budget max spent q (.shortPool q.literals n)
  | offset : d = 0 → Reason src d i n budget max spent q (.offset q.offset)
  | history : src.dict.size+i+n < d →
      Reason src d i n budget max spent q (.unavailable d (src.dict.size+i+n))
  | window : ¬src.ctx.allowed (i+q.literals) d →
      Reason src d i n budget max spent q (.distance d src.window)
  | block : max < spent+(q.literals+q.length) →
      Reason src d i n budget max spent q (.blockLimit (spent+(q.literals+q.length)) max)
  | output : spent+(q.literals+q.length) ≤ max → budget < spent+(q.literals+q.length) →
      Reason src d i n budget max spent q (.output (spent+(q.literals+q.length)) budget)

theorem violation_ok {src : Sources} {d i budget max spent : Nat} {q : Sequence}
    {n : Nat} (pool : n ≤ q.literals)
    (failed : ¬(sized q ∧ n = q.literals ∧ src.access (i+q.literals) d ∧
      0 < d ∧ d ≤ src.dict.size+i+n ∧ q.literals+q.length ≤ min budget max-spent)) :
    Reason src d i n budget max spent q (violation src d i n budget max spent q) := by
  rw [violation];split
  · exact .sequence (by assumption)
  next normal =>
    have sizedQ := Decidable.of_not_not normal
    split
    · exact .pool (by omega)
    next same =>
      have equal := Decidable.of_not_not same
      split
      · exact .offset (by assumption)
      next nonzero =>
        split
        · exact .history (by assumption)
        next valid =>
          split
          next forbid => exact .window forbid
          next legal =>
            have over : ¬ q.literals+q.length ≤ min budget max-spent :=
              fun h => failed ⟨sizedQ,equal,Decidable.of_not_not legal,by omega,by omega,h⟩
            rcases need (by omega : ¬spent+(q.literals+q.length) ≤ min budget max) with
              ⟨gt,eq⟩ | ⟨within,gt,eq⟩
            · rw [eq];exact .block gt
            · rw [eq];exact .output within gt

theorem failStart {p : Policy} {s : Incremental.State} {h : Header}
    {phase : Incremental.Start} {b : UInt8} {seen : Bool}
    (hit : Incremental.opening.next phase b = .accept (some h)) :
    consume p s (.frames seen) (.inl phase) b = .error (.window h.window p.maxWindow) ↔
      p.maxWindow < h.window := by
  rw [consume,hit,deliver,← tooWide (k := s.left)]
  cases start p s.left (some h) with
  | ok pair => cases pair;exact ⟨fun bad => by contradiction,fun bad => by contradiction⟩
  | error => simp only [errorBind,Except.error.injEq]

end RCompress.Zstd.Report
