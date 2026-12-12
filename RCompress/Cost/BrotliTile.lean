import RCompress.Algorithms.TileProbe
import RCompress.Core.Cost

namespace RCompress.Brotli.Uniform.Tile

/-- Compare schedules under a common work unit. Fixed includes
    book installation. Output charges every store, including inserts. -/
structure Price where
  fixed : Nat
  command : Nat
  refStart : Nat
  literal : Nat
  copied : Nat
  output : Nat
  deriving Repr

def inserted (t : Tile) (n : Nat) := t.count n * t.i

def work (price : Price) (n : Nat) (a : Tile) :=
  price.fixed + n*price.output + (a.count n)*price.command +
  n/a.span*price.refStart + a.inserted n*price.literal + (n-a.inserted n)*price.copied

def charge (price : Price) (n : Nat) (a : Tile) : Cost :=
  ⟨8*(if n ≤ 65536 then 9 else 10),work price n a,if n < a.span then 0 else 1⟩

variable {a b : Tile} {p n k : Nat}

theorem inserted_eq (ok : a.feasible n) :
    n = a.inserted n + n/a.span*a.j := by
  have parts := Nat.div_add_mod n a.span
  rw [Nat.mul_comm] at parts
  have full : n/a.span*a.span = n/a.span*a.i + n/a.span*a.j := Nat.mul_add ..
  have fit := ok.2
  simp only [fits,Bool.or_eq_true,beq_iff_eq] at fit
  unfold inserted count
  split <;> simp only [Nat.add_mul,Nat.zero_mul,Nat.one_mul] <;> omega

theorem inserted_steps (ok : a.Valid) (cov : a.Covers n k) :
    a.inserted n = k*a.i ∧ a.inserted n ≤ n := by
  obtain ⟨fit,rfl⟩ := (covers_iff ok).mp cov
  exact ⟨rfl,Nat.le.intro (inserted_eq ⟨ok,fit⟩).symm⟩

def select (price : Price) (n p : Nat) : Option Tile := do
  let a ← atPeriod n p
  if price.literal < price.copied ∧ n%p = 0 then
    let hi := min 5 (p-2)
    return ⟨hi,p-hi⟩
  return a

theorem select_ok (price : Price) (hit : select price n p = some a) :
    a.feasible n ∧ a.span = p := by
  obtain ⟨b,base,chosen⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨valid,eq⟩ := period_sound base
  have bound := span_bound valid.1
  split at chosen
  next upper =>
    cases chosen
    simp only [feasible,Valid,span,fits,Bool.or_eq_true,beq_iff_eq]
    rw [show min 5 (p-2) + (p-min 5 (p-2)) = p by omega]
    exact ⟨⟨by omega,.inl upper.2⟩,rfl⟩
  next => cases chosen; exact ⟨valid,eq⟩

theorem slope {x y s u v : Nat} (xy : x ≤ y) (ys : y ≤ s) (vu : v ≤ u) :
    x*u + (s-x)*v ≤ y*u + (s-y)*v := by
  have incr := Nat.mul_le_mul_left (y-x) vu
  rw [show s-x = (s-y)+(y-x) by omega,Nat.add_mul]
  have sum : x*u+(y-x)*u = y*u := by rw [← Nat.add_mul,Nat.add_sub_of_le xy]
  omega

theorem local_optimum (price : Price) (ok : a.feasible n) :
    ∃ b, select price n a.span = some b ∧ (charge price n b).NoWorse (charge price n a) := by
  obtain ⟨c,base,small⟩ := representative ok
  have hit : ∃ b, select price n a.span = some b := by
    rw [select,base]
    simp only [Option.bind_eq_bind,Option.bind_some]
    split <;> exact ⟨_,rfl⟩
  obtain ⟨b,hit⟩ := hit
  obtain ⟨valid,same⟩ := select_ok price hit
  have kEq : b.count n = a.count n := by simp [count,same]
  have choice :
      (b.i ≤ a.i ∧ price.copied ≤ price.literal) ∨
      (a.i ≤ b.i ∧ price.literal ≤ price.copied) ∨ b.i = a.i := by
    have guard := hit
    rw [select,base] at guard
    simp only [Option.bind_eq_bind,Option.bind_some] at guard
    split at guard
    next upper =>
      cases guard
      have bounds := ok.1
      simp only [span]
      unfold Valid at bounds
      omega
    next lower =>
      cases guard
      have u := ok.2
      have v := valid.2
      simp only [fits,Bool.or_eq_true,beq_iff_eq,same] at u v
      omega
  have x : b.inserted n ≤ n := Nat.le.intro (inserted_eq valid).symm
  have y : a.inserted n ≤ n := Nat.le.intro (inserted_eq ok).symm
  have bill : b.inserted n*price.literal + (n-b.inserted n)*price.copied ≤
      a.inserted n*price.literal + (n-a.inserted n)*price.copied := by
    rcases choice with low | high | sameI
    · have le : b.inserted n ≤ a.inserted n := by
        unfold inserted; rw [kEq]; exact Nat.mul_le_mul_left _ low.1
      exact slope le y low.2
    · have le : a.inserted n ≤ b.inserted n := by
        unfold inserted; rw [kEq];exact Nat.mul_le_mul_left _ high.1
      have dual := slope (s := n) (x := n-b.inserted n) (y := n-a.inserted n)
        (by omega) (by omega) high.2
      rw [Nat.sub_sub_self x,Nat.sub_sub_self y] at dual
      omega
    · have eq : b.inserted n = a.inserted n := by simp [inserted,kEq,sameI]
      rw [eq]
      exact Nat.le_refl _
  refine ⟨b,hit,?_⟩
  simp only [Cost.NoWorse,charge,work,kEq,same]
  omega

def reduced (price : Price) (n : Nat) :=
  (List.range 12).filterMap fun i => select price n (i+3)

theorem bound (price : Price) (n : Nat) : (reduced price n).length ≤ 12 := by
  simpa [reduced] using List.length_filterMap_le
    (l := List.range 12) (f := fun i => select price n (i+3))

theorem exact_frontier (price : Price) (n : Nat) (v : Cost) :
    Cost.Efficient (fun c => ∃ a ∈ reduced price n, c = charge price n a) v ↔
    Cost.Efficient (fun c => ∃ a : Tile, a.feasible n ∧ c = charge price n a) v := by
  apply Cost.frontier_eq
  · rintro _ ⟨a,h,rfl⟩
    obtain ⟨_,_,hit⟩ := List.mem_filterMap.mp h
    exact ⟨a,(select_ok _ hit).1,rfl⟩
  · rintro _ ⟨a,ok,rfl⟩
    obtain ⟨b,hit,le⟩ := local_optimum price ok
    have bound := span_bound ok.1
    exact ⟨_,⟨b,List.mem_filterMap.mpr ⟨a.span-3,List.mem_range.mpr (by omega),
      by rw [Nat.sub_add_cancel bound.1];exact hit⟩,rfl⟩,le⟩

end RCompress.Brotli.Uniform.Tile
