import RCompress.Algorithms.Waves.ProbeOptimal

namespace RCompress.LZ.Wave.Joint.Probe.Tree
variable {n : Nat}

/-- Read fees through the first positive answer. Then read the shared bit.
    Read all remaining fees only if the shared bit is on. -/
def scan : List (Key n) → Tree n
  | [] => .done (fun _ => false)
  | j::js =>
    let tail := scan js
    .ask j fun on =>
      if on then
        .ask none fun live =>
          if live then collect js fun z => .done (fun i => some i == j || z (some i))
          else .done (fun _ => false)
      else tail

theorem answer (qs : List (Key n)) (x : Input n) (i : Fin n) :
    (scan qs).run x i = if some i ∈ qs then output x i else false := by
  induction qs with
  | nil => simp [scan,run]
  | cons j js ih =>
    rw [scan,run]
    cases seen : x j
    · simp only [Bool.false_eq_true,ite_false,ih,List.mem_cons]
      by_cases hit : some i = j
      · subst j
        simp [output,seen]
      · simp [hit]
    · simp only [ite_true,run]
      cases live : x none
      · simp [output,live,run]
      · rw [ite_eq_left (by decide),(read ..).2]
        by_cases hit : some i = j
        · subst j
          simp [output,live,seen,run]
        · simp [output,live,hit,run,capture]

theorem scan_ok {qs : List (Key n)} (all : All qs) : (scan qs).Exact := by
  intro x
  funext i
  rw [answer,ite_eq_left (all i)]

theorem quiet_path {qs : List (Key n)} {x : Input n} (silent : ∀ j ∈ qs, x j = false) :
    (scan qs).path x = qs := by
  induction qs with
  | nil => rfl
  | cons j js ih =>
    rw [scan,path,silent j List.mem_cons_self]
    exact congrArg (j :: ·) (ih (fun u mem => silent u (List.mem_cons_of_mem _ mem)))

theorem reached (x : Input n) (j : Key n) (js : List (Key n)) (yes : x j) :
    (scan (j::js)).path x = j :: none :: (if x none then js else []) := by
  simp only [scan,path,yes,ite_true]
  split
  next live => simp [(read ..).1,path]
  next => rfl

end RCompress.LZ.Wave.Joint.Probe.Tree
