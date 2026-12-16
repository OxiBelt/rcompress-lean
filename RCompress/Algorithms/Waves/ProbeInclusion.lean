import RCompress.Algorithms.Waves.ProbeScan

namespace RCompress.LZ.Wave.Joint.Probe.Tree
variable {n : Nat} {t : Tree n}

theorem always_header (ok : t.Exact) (seen : none ∈ t.path (blank n)) (x : Input n) :
    none ∈ t.path x := by
  apply Classical.byContradiction
  intro no
  have quiet := unpaid (ok.cert x) no
  have same : Agrees (t.path x) x (blank n) := by
    intro j mem
    cases j with
    | none => contradiction
    | some i => exact quiet i
  exact no ((transcript same).1 ▸ seen)

theorem inspect_subset (ok : t.Exact) (seen : none ∈ t.path (blank n)) (x : Input n) :
    (inspect n).path x ⊆ t.path x := by
  have head := always_header ok seen x
  rw [(header x).1,headerFirst]
  split
  next yes =>
    have all := missing (ok.cert x) (by simp [yes])
    intro j _
    cases j with
    | none => exact head
    | some i => exact all i
  next => exact fun _ h => List.mem_singleton.mp h ▸ head

theorem continue_scan (ok : t.Exact) (x : Input n) {qs pre : List (Key n)}
    (noneSeen : none ∉ qs) (trail : t.path (blank n) = pre ++ qs)
    (same : Agrees pre (blank n) x) : (scan qs).path x ⊆ t.path x := by
  induction qs generalizing pre with
  | nil => exact List.nil_subset _
  | cons j js ih =>
    obtain ⟨more,path⟩ := before trail same
    have hit : j ∈ t.path x := by rw [path];simp
    simp only [List.mem_cons,not_or] at noneSeen
    have notHead := noneSeen.1
    cases bit : x j
    · have agree : Agrees (pre++[j]) (blank n) x := by
        intro a live
        rcases List.mem_append.mp live with h|last
        · exact same a h
        · obtain rfl := List.mem_singleton.mp last
          exact bit.symm
      have smaller := ih noneSeen.2
        (pre := pre++[j]) (by simpa using trail) agree
      rw [scan,Tree.path,bit]
      exact List.cons_subset.mpr ⟨hit,smaller⟩
    · rw [reached x j js bit]
      have headerSeen : none ∈ t.path x := by
        apply Classical.byContradiction
        intro missingHeader
        have no := unpaid (ok.cert x) missingHeader
        cases j with
        | none => contradiction
        | some i => simp [no i] at bit
      refine List.cons_subset.mpr ⟨hit,List.cons_subset.mpr ⟨headerSeen,?_⟩⟩
      split
      next yes =>
        have all := missing (ok.cert x) (by simp [yes])
        intro i _
        cases i with
        | none => exact headerSeen
        | some a => exact all a
      next => exact List.nil_subset _

theorem scan_subset (ok : t.Exact) (no : none ∉ t.path (blank n)) (x : Input n) :
    (scan (t.path (blank n))).path x ⊆ t.path x :=
  continue_scan ok x no (pre := []) rfl (by simp [Agrees])

end RCompress.LZ.Wave.Joint.Probe.Tree
