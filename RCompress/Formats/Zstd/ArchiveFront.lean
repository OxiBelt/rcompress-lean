import RCompress.Formats.Zstd.Assemble

namespace RCompress.Zstd.Retarget.Archive
open SeriesCost

def shifted (ps : List Piece) (c : Bill) : Bill := ⟨base ps+c.bytes,c.peak⟩

def bills (ps : List Piece) (allow : Select) :=
  (synchronize (jobs allow ps)).map (shifted ps)

def Offered (ps : List Piece) (allow : Select) (c : Bill) :=
  ∃ d, Real (jobs allow ps) d ∧ c = shifted ps d

def EfficientWire (ps : List Piece) (allow : Select) (c : Bill) :=
  Offered ps allow c ∧ ∀ d, Offered ps allow d → Covers d c → d = c

def emit (ps : List Piece) (allow : Select) (cap : Nat) : Option (Bytes × Bill) := do
  let rs ← schedule fee cap ((jobs allow ps).map Task.options)
  let xs ← render ps rs
  return (xs,shifted ps (bill fee rs))

variable {p : Policy} {g : Goal} {xs ys out : Bytes} {ps : List Piece} {cap : Nat}
  {allow : Select} {c d : Bill}

theorem shifted_order :
    Covers (shifted ps c) (shifted ps d) ↔ Covers c d := by
  simp [shifted,Covers]

theorem front :
    c ∈ bills ps allow ↔ EfficientWire ps allow c := by
  rw [bills,List.mem_map]
  constructor
  · rintro ⟨price,mem,rfl⟩
    obtain ⟨valid,good⟩ := frontier.mp mem
    refine ⟨⟨price,valid,rfl⟩,?_⟩
    rintro _ ⟨r,ok,rfl⟩ le
    exact congrArg _ (good _ ok (shifted_order.mp le))
  · rintro ⟨⟨price,ok,rfl⟩,best⟩
    refine ⟨price,frontier.mpr ⟨ok,?_⟩,rfl⟩
    intro r valid le
    have e := best _ ⟨r,valid,rfl⟩ (shifted_order.mpr le)
    cases r; cases price
    simp [shifted] at e
    rw [e.1,e.2]

theorem output (ok : Collected p g ps xs out) (ne : xs ≠ [])
    (result : emit ps allow cap = some (ys,c)) :
    c ∈ bills ps allow ∧ c.peak ≤ cap ∧ ys.length = c.bytes ∧
    ∀ rule, g.requires rule → Stream (g.apply p rule) ys out := by
  obtain ⟨rs,path,more⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨wire,done,last⟩ := Option.bind_eq_some_iff.mp more
  cases last
  have fit := (best path).1
  obtain ⟨data,e,length,valid⟩ := preserves ok ne (sound fit.1)
  rw [done] at e
  cases e
  have mem : bill fee rs ∈ synchronize (jobs allow ps) := exact.mpr (SeriesCost.selected path)
  exact ⟨List.mem_map.mpr ⟨_,mem,rfl⟩,fit.2,length,valid⟩

theorem obtain_point (ok : Collected p g ps xs out) (ne : xs ≠ [])
    (mem : c ∈ bills ps allow) :
    ∃ data, emit ps allow c.peak = some (data,c) := by
  obtain ⟨cost,selected,rfl⟩ := List.mem_map.mp mem
  obtain ⟨rs,path,eq⟩ := Option.map_eq_some_iff.mp (SeriesCost.exact.mpr (exact.mp selected))
  obtain ⟨data,done,_⟩ := preserves ok ne (sound (best path).1.1)
  exact ⟨data,by simp [emit,shifted,path,done,eq]⟩

theorem best_at
    (result : emit ps allow cap = some (ys,c))
    (other : Offered ps allow d) (le : d.peak ≤ cap) : Better c d := by
  obtain ⟨rs,path,more⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp more
  cases last
  obtain ⟨cost,valid,rfl⟩ := other
  obtain ⟨price,⟨alt,uses,rfl⟩,bound⟩ := complete valid
  have altOk := (best path).2 alt ⟨uses,Nat.le_trans bound.2 le⟩
  have compare := altOk.trans bound.better
  simp [Better,shifted] at compare ⊢
  exact compare

end RCompress.Zstd.Retarget.Archive
