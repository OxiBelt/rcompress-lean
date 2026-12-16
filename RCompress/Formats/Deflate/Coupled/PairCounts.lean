import RCompress.Formats.Deflate.Coupled.DetailedCensus
import RCompress.Formats.Deflate.Coupled.UniversalPairs

namespace RCompress.Deflate.Coupled.Pairs
open RCompress.Deflate.Dynamic Wire PrefixCode

open RCompress.Deflate.Dynamic.Floor

structure Gap (p : Prices) (n c : Nat) (s : Totals) (j : Nat) : Prop where
  live : s.live p
  paid : s.bill p+3*j ≤ c
  noSeed : s.direct = 0
  seedZero : 0 < n → 0 < s.zeros+s.longs
  short : j ≤ s.zeros
  reach : n ≤ 138*s.longs+6*s.repeats+s.zeros+9*j
  capacity : 2*n ≤ 5*c+236*s.longs

theorem blank {v j : Nat} {ws : List Nat} {s : Totals} (h : Band.Cover v ws s j)
    (zero : ∀ w ∈ ws, w = 0) : s.direct = 0 := by
  induction h with
  | nil => rfl
  | @step p w n t l ys u m hd _ ih =>
    obtain ⟨one,tail⟩ := List.forall_mem_append.mp zero
    have pos := hd.1
    have value := one w (List.mem_replicate.mpr ⟨by omega,rfl⟩)
    have low := hd.2.1.2 value
    simp only [Totals.plus,low,ih tail,Nat.zero_add]

theorem gapCount {m : Metadata} {rs : List Run} {n : Nat} {prev : Option Nat}
    (zero : Describe.Plan (Describe.prices m) prev (List.replicate n 0) rs)
    (fresh : prev ≠ some 0) :
    ∃ s j, Gap (Floor.prices m) n (Describe.cost (Describe.prices m) rs) s j := by
  have plan : Describe.Plan (Describe.prices m) (some 1) (List.replicate n 0) rs := by
    cases n with
    | zero => rw [zero.nil];exact .empty _
    | succ n =>
      rw [List.replicate_succ] at zero ⊢
      exact zero.changed fresh
  obtain ⟨path,len⟩ := plan.encode (Describe.correspond m)
  obtain ⟨s,j,bill,tiles,paid⟩ := Band.detail path
  rw [len] at bill paid
  have none := blank tiles (by simp [List.mem_replicate])
  have reach := tiles.count.2
  rw [List.length_replicate,Band.quota] at reach
  have cap := bill.capacity
  rw [List.length_replicate] at cap
  refine ⟨s,j,bill.live,paid,none,?_,tiles.count.1,by omega,cap⟩
  intro nonempty
  exact bill.exit (by decide) (List.mem_replicate.mpr ⟨by omega,rfl⟩)

end RCompress.Deflate.Coupled.Pairs
