import RCompress.Formats.Zstd.Reverse.DeferredWidth
import RCompress.Formats.Zstd.Reverse.DeferredTariff
import RCompress.Algorithms.Waves.GroupedStep

namespace RCompress.Zstd.Backward.Deferred
open LZ Wave Wave.Joint

def address (cap : Nat) (s : Deferred.State) :=
  UInt64.ofNat (code cap (Pattern.read s.openFees))

def rebuild (cap : Nat) (k : UInt64) := (recover cap k.toNat).book

abbrev Live (q : Search.Query) (i : Nat) :=
  Viable (machine q).tariff q.task.work.restricted q.task.width q.task.work.cap i

variable {q : Search.Query} {i : Nat} {x y : Joint.Row Deferred.State Unit}

theorem Live.fields (ok : Live q i x) :
    let s := Pattern.scan x.tokens
    s.Valid ∧ s.Fits q.task.work.cap ∧ s.book = x.code.state.openFees := by
  have step : q.task.work.candidates.Route i x.tokens := (HistoryGraph.route.mp ok.1).1
  have src := Joint.sound q.task.work.candidates i _ step
  have ⟨yes,h⟩ := Pattern.exact x.tokens
  refine ⟨yes,Pattern.within src ok.2.1,?_⟩
  rw [h,(machine q).unique.mp ok.2.2.1,machine,shape]

theorem Live.inverse (ok : Live q i x) :
    let cap := q.task.work.cap
    let k := address cap x.code.state
    k.toNat < 2^56 ∧ rebuild cap k = x.code.state.openFees := by
  have ⟨valid,fit,eq⟩ := Live.fields ok
  have bound : q.task.work.cap ≤ 131071 := Nat.min_le_left ..
  have size := fits56 bound fit
  have le : code q.task.work.cap (Pattern.scan x.tokens) < 2^64 := by omega
  simp only [address,rebuild,← eq,Pattern.roundtrip valid,UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt le,(exact_code fit).2]
  exact ⟨size,trivial⟩

theorem Live.same (left : Live q i x) (right : Live q i y) :
    x.code.state = y.code.state ↔
      x.code.state.base = y.code.state.base ∧
      address q.task.work.cap x.code.state = address q.task.work.cap y.code.state := by
  constructor
  · intro eq;rw [eq];exact ⟨rfl,rfl⟩
  · rintro ⟨eq,same⟩
    have h := (Live.inverse left).2.symm.trans <| (congrArg (rebuild q.task.work.cap) same).trans
      (Live.inverse right).2
    cases a : x.code.state
    cases b : y.code.state
    rw [a,b] at eq h
    exact State.mk.injEq .. |>.mpr ⟨eq,h⟩

end RCompress.Zstd.Backward.Deferred
