import RCompress.Formats.Brotli.Snapshots.Order.GlobalOptimum
import RCompress.Formats.Brotli.Snapshots.Order.SinglePageBound

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

open Palette

abbrev Layout := Nat × Page.Ends.Compressed

def candidate (base vs : List UInt64) (u : Nat) : Option Layout :=
  if vs.length ≤ 8*u then none
  else (alignedRow u base vs).map fun x => (u,x)

def layouts (us : List Nat) (base vs : List UInt64) : List Layout :=
  (0,Page.Ends.table 0 base vs) :: us.filterMap (candidate base vs)

def smallest (us : List Nat) (base vs : List UInt64) : Layout :=
  (layouts us base vs).minOn (fun p => p.2.bytes) (by simp [layouts])

def Divides (len : Nat) (us : List Nat) :=
  ∀ u ∈ us, u = 0 ∨ len ≤ 8*u ∨ len%(8*u) = 0

variable {base vs : List UInt64} {us : List Nat}

theorem built (ok : Represents base vs) {v : Layout}
    (mem : v ∈ layouts us base vs) : v.1 ∈ 0::us ∧ Minimum v.1 vs v.2 := by
  rcases List.mem_cons.mp mem with rfl|rest
  · exact ⟨List.mem_cons_self,oneTable ok⟩
  obtain ⟨u,h,got⟩ := List.mem_filterMap.mp rest
  rw [candidate] at got
  split at got
  · contradiction
  next =>
    obtain ⟨a,hit,rfl⟩ := Option.map_eq_some_iff.mp got
    exact ⟨List.mem_cons_of_mem _ h,solvedRow ok hit⟩

theorem localBest (ok : Represents base vs) (us : List Nat) :
    (smallest us base vs).1 ∈ 0::us ∧
      Minimum (smallest us base vs).1 vs (smallest us base vs).2 :=
  built ok List.minOn_mem

theorem cheap {v : Layout} (h : v ∈ layouts us base vs) :
    (smallest us base vs).2.bytes ≤ v.2.bytes :=
  List.apply_minOn_le_of_mem (f := fun p : Layout => p.2.bytes) h

theorem global (ok : Represents base vs) (fit : base.length ≤ 16) (len : vs.length < 2^24)
    (aligned : Divides vs.length us) {u : Nat} (allow : u ∈ 0::us)
    {other : List UInt64} (legal : Represents other vs) :
    (smallest us base vs).2.bytes ≤ (Page.Ends.table u other vs).bytes := by
  have low : (smallest us base vs).2.bytes ≤ (Page.Ends.table 0 other vs).bytes :=
    Nat.le_trans (cheap List.mem_cons_self) ((oneTable ok).2 other legal)
  rcases List.mem_cons.mp allow with rfl|h
  · exact low
  by_cases cover : vs.length ≤ 8*u
  · exact Nat.le_trans low (unpaged cover)
  have shape : u = 0 ∨ vs.length%(8*u) = 0 := (aligned u h).imp_right
    (fun cases => cases.resolve_left cover)
  obtain ⟨order,got⟩ := existsAligned shape fit len
  let row := Page.Ends.table u (arrange base order) vs
  have live : (u,row) ∈ layouts us base vs := by
    apply List.mem_cons_of_mem
    exact List.mem_filterMap.mpr ⟨u,h,by simp [candidate,cover,alignedRow,got,row]⟩
  exact Nat.le_trans (cheap live) ((built ok live).2.2 _ legal)

end Pages

end RCompress.Brotli.Snapshots.OrderDP
