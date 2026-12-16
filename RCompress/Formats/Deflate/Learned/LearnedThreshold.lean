import RCompress.Formats.Deflate.Learned.LearnedEarly
import RCompress.Algorithms.Waves.GatedTable

namespace RCompress.Deflate.Learned.Model
open LZ Wave Wave.Joint

variable {b : Model} {r : Request} {ts : List Token} {h out : Bytes} {i : Nat}

theorem suffix (b : Model) (source : Expands Deflate.limits h ts out)
    (short : out.length ≤ r.source.length) :
    ts.all b.enabled = decide (Reprice.paid b.books (Reprice.hard r.source) ts <
      Reprice.hard r.source) := by
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true,decide_eq_true_eq]
  change Tariff.Inside b.enabled ts ↔ _
  rw [supported_iff b source]
  exact ⟨fun active => Nat.lt_succ_of_le (Nat.le_trans (Reprice.ceiling source active _)
    (Nat.mul_le_mul_left _ short)),Reprice.ready_below source b.end_present⟩

theorem certified (b : Model) (r : Request) :
    Gate.Certified (b.tariff r) b.enabled r.work.restricted r.width r.work.cap
      r.history.length (Reprice.hard r.source) := by
  intro i after x live
  have path : r.work.candidates.Route i x.tokens := (HistoryGraph.route.mp live.1).1
  have legal := Joint.sound r.work.candidates i x.tokens path
  have small : (LZ.remaining r.work.candidates.input i).length ≤ r.source.length := by
    rw [remaining_length]
    have len : r.work.candidates.input.size = r.history.length + r.source.length := by
      simp [Work.candidates,Graph.indexed,Work.input,JointFixed.Request.work]
    omega
  rw [Gate.test,belowLimit,Flat.unique.mp live.2.2.1]
  exact b.suffix (r := r) legal small

theorem same_rows (b : Model) (wide : 0 < r.width) (after : r.history.length ≤ i) :
    solved (guardTariff b r) r.work.restricted r.width r.work.cap i =
      (solved (b.tariff r) r.work.restricted r.width r.work.cap i).filter
        (Gate.test b.enabled) :=
  Gate.rows (b.certified r) wide after _ (by omega)

def incoming (g : Tariff Unit Unit) (r : Request) (i : Nat) :=
  expand g r.work.restricted r.width r.work.cap i
    (solved g r.work.restricted r.width r.work.cap)

theorem no_more (b : Model) (wide : 0 < r.width) (after : r.history.length ≤ i) :
    let early := incoming (guardTariff b r) r i
    let original := incoming (b.tariff r) r i
    early.length ≤ original.length ∧ (Row.order Unit Unit).cost early ≤
      (Row.order Unit Unit).cost original :=
  Gate.work (b.certified r) wide after

end RCompress.Deflate.Learned.Model
