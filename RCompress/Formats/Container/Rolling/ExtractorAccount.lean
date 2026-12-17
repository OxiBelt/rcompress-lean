import RCompress.Formats.Container.Rolling.ArchiveTraffic

namespace RCompress.Container.Rolling
open RCompress.Brotli RCompress.Brotli.Growth
open RCompress.LZ.Reservation.Scheduled RCompress.Wire
open Container.Stream

variable {strategy : Strategy} {p : Policy} {s : Standard} {k j : Nat} {a : Status}
    {r t cap : Nat} {cs : List Located} {parts : List Bytes} {out : Archive}

theorem balance (hit : audit strategy p s ({},k) cs = some (a,r,t)) :
    k = declared cs + a.2 := by
  have start : Matches ({},k) ({},k) := ⟨rfl,rfl,.none⟩
  have pair := folded start strategy p s cs
  rw [← erases,hit,Extraction.execute_eq] at pair
  generalize eq : execute p s {} k cs = result at pair
  cases pair with
  | @some _ state same =>
    obtain ⟨m,left⟩ := state
    have charged := (execute_iff.mp eq).balance
    have endEq : a.2 = left := same.1
    rwa [endEq]

theorem closed (hit : audit strategy p s ({},k) cs = some (a,r,t))
    (done : deliver a = some (out,j)) :
    t ≤ r ∧ r ≤ declared cs ∧ k = declared cs + j := by
  have bill := balance hit
  obtain ⟨charge,y,ok⟩ := account (u := ({},k)) (y := ({},k)) ⟨rfl,rfl,.none⟩ hit
  rw [deliver] at done
  split at done
  next endOk =>
    have quiet := (show Valid a.2 a.1.running from ok.account).empty
      (Bool.and_eq_true_iff.mp endOk).1
    have rem : a.2 = j := (Prod.mk.inj (Option.some.inj done)).2
    simp only [Pays,quiet.1,quiet.2] at charge
    exact ⟨by simpa [rear] using charge.2, by simpa [debt] using charge.1,by rwa [← rem]⟩
  next => contradiction

/-- Every accepted packet run has a matching replay of the charged
    steps. Both data extractions and rear rotations are bounded by the
    actual output debit, even across independent channel lifetimes. -/
theorem report (hit : Rolling.decode strategy p s k cap parts = some (out,j)) :
    ∃ f a r t, Container.inspect p.profile parts.flatten = some f ∧ Sink.allowed cap f ∧
      audit strategy p s ({},k) f.entries = some (a,r,t) ∧ deliver a = some (out,j) ∧
      t ≤ r ∧ r ≤ declared f.entries ∧ k = declared f.entries+j := by
  rw [Rolling.decode,Sink.limited] at hit
  obtain ⟨f,inspected,endOk⟩ := Option.bind_eq_some_iff.mp hit
  split at endOk
  next allowed =>
    change (f.entries.foldlM (step strategy p s) ({},k)).bind deliver = some (out,j) at endOk
    rw [← erases] at endOk
    cases run : audit strategy p s ({},k) f.entries with
    | none => rw [run] at endOk;contradiction
    | some payload =>
      obtain ⟨state,reads,turns⟩ := payload
      rw [run] at endOk
      exact ⟨f,state,reads,turns,inspected,allowed,run,endOk,closed run endOk⟩
  next => contradiction

end RCompress.Container.Rolling
