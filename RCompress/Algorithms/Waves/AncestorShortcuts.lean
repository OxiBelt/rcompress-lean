import RCompress.Algorithms.Waves.WaveFrontier

namespace RCompress.LZ.Wave

/-- Every internal index of the new program has advanced at least
    one step in the old program's predecessor chain. This concerns
    dependencies only, not the byte supplied at a terminal. -/
structure Shortens (xs ys : List Op) : Prop where
  length : xs.length = ys.length
  parent : ∀ i, i ≤ xs.length → ∃ n, 0 < n ∧ Wave.parent ys i = ancestor xs n i

namespace Shortens

variable {xs ys zs : List Op} {t e : Nat}

theorem power (ok : Shortens xs ys) (k : Nat) (fit : t ≤ xs.length) :
    ∃ n, k ≤ n ∧ ancestor ys k t = ancestor xs n t := by
  induction k with
  | zero => exact ⟨0,Nat.le_refl _,rfl⟩
  | succ k ih =>
    obtain ⟨n,le,first⟩ := ih
    obtain ⟨m,pos,second⟩ := ok.parent _ (Nat.le_trans (within ys k t) fit)
    exact ⟨n+m,by omega,by rw [ancestor,second,first,Wave.add]⟩

theorem monotone (ok : Shortens xs ys) (k : Nat) (fit : t ≤ xs.length) :
    ancestor ys k t ≤ ancestor xs k t := by
  obtain ⟨n,le,eq⟩ := ok.power k fit
  rw [eq]
  exact more xs le t

theorem trans (a : Shortens xs ys) (b : Shortens ys zs) : Shortens xs zs := by
  refine ⟨a.length.trans b.length,?_⟩
  intro i le
  obtain ⟨n,pos,eq⟩ := b.parent i (by rw [← a.length];exact le)
  obtain ⟨m,ne,same⟩ := a.power n le
  exact ⟨m,Nat.lt_of_lt_of_le pos ne,eq.trans same⟩

theorem earlier (ok : Shortens xs ys) (m : Mode) (fit : e ≤ xs.length) :
    earliest ys m e ≤ earliest xs m e := by
  have limit : high ys (2^m.stages) e ≤ high xs (2^m.stages) e := by
    apply high_iff.mpr
    intro i le
    exact Nat.le_trans (ok.monotone _ (Nat.le_trans le fit))
      (high_iff.mp (Nat.le_refl _) i le)
  rw [earliest,earliest];omega

theorem prefixSchedule (ok : Shortens xs ys) {menu : List Mode} {ts : List Task}
    (fit : e ≤ xs.length) (valid : Schedule menu (xs.take e) ts) :
    Schedule menu (ys.take e) ts := by
  induction e using Nat.strongRecOn generalizing ts with
  | ind e ih =>
    by_cases base : e = 0
    · subst e;simpa using valid
    obtain ⟨i,m,pre,yes,can,le,plan,rfl⟩ := lastAt valid (by omega) fit
    have before := ih i le (Nat.le_trans (Nat.le_of_lt le) fit) plan
    exact finishAt before yes (by rw [← ok.length];exact fit)
      (Nat.le_trans (ok.earlier m fit) can) le

theorem schedule (ok : Shortens xs ys) {menu : List Mode} {ts : List Task}
    (valid : Schedule menu xs ts) : Schedule menu ys ts := by
  have keep := ok.prefixSchedule (e := xs.length) (Nat.le_refl _) (ts := ts)
    (by rw [List.take_length];exact valid)
  rwa [ok.length,List.take_length] at keep

end Shortens
end RCompress.LZ.Wave

namespace RCompress.LZ.Wave.Shortens

variable {xs ys : List Op} {menu : List Mode} {f : Fee} {h v : Bytes}

theorem covered (ok : Shortens xs ys) {α : Type} (g : Metric α)
    {x : Label α} (mem : x ∈ g.solve menu xs) :
    ∃ y ∈ g.solve menu ys, g.le y.price x.price := by
  obtain ⟨valid,cost⟩ := g.valid mem
  rw [cost]
  exact g.covers (ok.schedule valid)

theorem price (ok : Shortens xs ys) {p : DP.Path} (hit : DP.solve menu f xs = some p) :
    ∃ q, DP.solve menu f ys = some q ∧ q.cost ≤ p.cost := by
  obtain ⟨valid,bill⟩ := DP.solved hit
  rw [bill]
  exact (DP.optimal menu f ys).covers p.tasks (by
    rw [List.take_length];exact ok.schedule valid.1)

theorem same (ok : Shortens xs ys) (old : execute h xs = some v) (new : execute h ys = some v)
    {ts : List Task} (valid : Schedule menu xs ts) :
    perform menu h xs ts = perform menu h ys ts := by
  rw [valid.execute old,(ok.schedule valid).execute new]

/-- Increasing a distance is insufficient for the multistage test.
    The origin may change to a longer chain with the same byte. -/
def pair : List Op := [.byte 65,.back 1,.byte 65,.back 1]
def farther : List Op := [.byte 65,.back 1,.byte 65,.back 2]

theorem loss : execute [] pair = some [65,65,65,65] ∧ execute [] farther = execute [] pair ∧
    materialize [] pair 1 = execute [] pair ∧ materialize [] farther 1 = none ∧
    earliest pair ⟨4,1⟩ 4 = 0 ∧ earliest farther ⟨4,1⟩ 4 = 1 := by decide +kernel

theorem separate : ¬ Shortens pair farther := by
  intro ok
  have h := ok.earlier (e := 4) ⟨4,1⟩ (by decide)
  rw [loss.2.2.2.2.1,loss.2.2.2.2.2] at h
  contradiction

end RCompress.LZ.Wave.Shortens
