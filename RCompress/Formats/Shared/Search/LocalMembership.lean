import RCompress.Formats.Shared.Search.OperationClass

namespace RCompress.Shared.Search
open Brotli Brotli.Scalars

def Family.test (f : Family) (xs ys : Bytes) : Mask :=
  match f with
  | .fixed a => if a.run xs = ys then .any else .reject
  | .moving mode => Mask.scan mode .any xs ys

theorem Family.test_iff (f : Family) (p : Parameter) (xs ys : Bytes) :
    (f.test xs ys).Allows p ↔ (f.op p).run xs = ys := by
  cases f with
  | fixed a =>
    by_cases eq : a.run xs = ys
    · simp [test,op,eq,Mask.top]
    · simp [test,op,eq,Mask.bottom]
  | moving mode => cases mode <;> exact Mask.scanExact ..

def selectors (p : Parameter) : List Mask :=
  [.any,.low7 ⟨p.val%128,Nat.mod_lt _ (by decide)⟩,
    .low11 ⟨p.val%2048,Nat.mod_lt _ (by decide)⟩,.only p]

theorem selector_iff (p : Parameter) (m : Mask) : m ∈ selectors p ↔ m.Allows p := by
  cases m with
  | only r => simp [selectors,Mask.pinned];exact eq_comm
  | reject => simp [selectors,Mask.bottom]
  | any => simp [selectors,Mask.top]
  | low7 r => simp [selectors,Mask.Allows,Mask.step,Mask.key,Fin.ext_iff];omega
  | low11 r => simp [selectors,Mask.Allows,Mask.step,Mask.key,Fin.ext_iff];omega

def cells (p : Parameter) := (selectors p).map Mask.pack

theorem uniqueCells (p : Parameter) : (cells p).length = 4 ∧ (cells p).Nodup := by
  refine ⟨rfl,?_⟩
  simp [cells,selectors,Mask.pack,Fin.ext_iff] <;> omega

theorem exactCells (p : Parameter) (m : Mask) : m.pack ∈ cells p ↔ m.Allows p := by
  rw [cells,List.mem_map,← selector_iff]
  constructor
  · rintro ⟨a,ha,e⟩
    have eq := congrArg Mask.unpack e
    rw [Mask.encodeDecode,Mask.encodeDecode] at eq
    exact eq ▸ ha
  · exact fun h => ⟨_,h,rfl⟩

theorem commonCells (a b : Parameter) :
    Mask.pack (.only a) ∈ cells b ↔ b = a := by rw [exactCells,Mask.pinned]

end RCompress.Shared.Search
