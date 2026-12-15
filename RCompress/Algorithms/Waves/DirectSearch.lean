import RCompress.Algorithms.Waves.HistoryGraph

namespace RCompress.LZ.Wave.Joint

/-- Transport an answer along equality of the admitted portion
    of two route domains, keeping the real program witnesses. -/
theorem Answer.change {σ τ : Type} {g : Tariff σ τ} {w cap : Nat}
    {xs : List (Solution σ τ)} {a b : Domain} (ok : Answer g a w cap xs)
    (same : ∀ ts, Rebase.required ts ≤ cap → (a ts ↔ b ts)) :
    Answer g b w cap xs := by
  refine ⟨?_,?_,ok.distinct⟩
  · intro x hit
    obtain ⟨route,code,price,prog,rest⟩ := ok.valid x hit
    exact ⟨(same _ prog.required_le).mp route,code,price,prog,rest⟩
  · rintro price ⟨ts,hit,code,ops,prog,rest⟩
    exact ok.covers price ⟨ts,(same _ prog.required_le).mpr hit,code,ops,prog,rest⟩

structure Work where
  limits : Limits
  history : Bytes
  source : Bytes
  slots : Nat
  depth : Nat
  width : Nat
  allowance : Nat
  deriving Repr

namespace Work

def cap (j : Work) := min j.limits.window j.allowance

def input (j : Work) := (j.history++j.source).toArray

def candidates (j : Work) := Graph.indexed j.limits j.input j.slots j.depth

def restricted (j : Work) := HistoryGraph.clip j.limits j.input j.slots j.depth j.cap

def routes (j : Work) := j.candidates.Route j.history.length

def domain (j : Work) : Domain := fun ts => Expands j.limits j.history ts j.source

def Full (j : Work) := 3 ≤ j.limits.minLength ∧ j.cap ≤ j.depth

variable {σ τ : Type} [DecidableEq σ] (j : Work) (g : Tariff σ τ)

def solve := Ring.search g j.restricted j.width j.cap j.history.length
  (min (span j.restricted) j.source.length)

def measured := Ring.search g j.restricted j.width j.cap j.history.length
  (Ring.horizon j.restricted j.history.length)

end Work
end RCompress.LZ.Wave.Joint

namespace RCompress.LZ.Wave.Joint.Work

variable {σ τ : Type} [DecidableEq σ] (j : Work) (g : Tariff σ τ)

theorem remaining : j.restricted.input.size - j.history.length = j.source.length := by
  simp [restricted,HistoryGraph.clip,Graph.indexed,input]

theorem eq : j.solve g = search g j.restricted j.width j.cap j.history.length := by
  have ok := Ring.defaultSlots j.restricted j.history.length
  rw [j.remaining] at ok
  exact Ring.preserved ok

theorem equal : j.measured g = j.solve g := by rw [measured,Ring.reduced,eq]

theorem sound : Sound j.routes j.limits j.history j.source := by
  intro ts hit
  exact (parse_initial ..).mp (Graph.legal_route hit)

theorem valid (wide : 0 < j.width) : Answer g j.routes j.width j.cap (j.solve g) := by
  rw [j.eq]
  apply (answer _ _ wide _ _).change
  intro ts room
  exact HistoryGraph.route.trans (and_iff_left room)

theorem full (wide : 0 < j.width) (all : j.Full) :
    Answer g j.domain j.width j.cap (j.solve g) := by
  rw [j.eq]
  apply (answer _ _ wide _ _).change
  intro ts room
  have limit : min j.limits.window j.cap ≤ j.depth := Nat.le_trans (Nat.min_le_right ..) all.2
  exact (HistoryGraph.total all.1 limit).trans ((and_iff_left room).trans (parse_initial ..))

theorem complete (wide : 0 < j.width) (all : j.Full) (x : Price) :
    x ∈ (j.solve g).map Solution.price ↔
      x ∈ Oracle.reference g j.limits j.history j.source j.width j.cap :=
  (j.full g wide all).exact.trans Oracle.exact.symm

theorem replay (wide : 0 < j.width) {x : Solution σ τ} (hit : x ∈ j.solve g) :
    x.run j.width j.cap j.history = some j.source ∧
    Rebase.demand (Shortcut.program j.cap x.tokens) ≤ j.cap := by
  have ok := (j.valid g wide).valid _ hit
  exact ok.execute (j.sound x.tokens ok.1)

end RCompress.LZ.Wave.Joint.Work
