import RCompress.Formats.Zstd.Huffman.Reduction.RetainedCells

namespace RCompress.Zstd.Huffman.Reduction
open Wire FSE Alternating

def SameCell (t u : Table) (s : Nat) :=
  ∀ (i : Nat) (b : Interval), t.cells[i]? = some (⟨s,b⟩ : Cell) → u.cells[i]? = some (⟨s,b⟩ : Cell)

variable {s : Nat} {t u : Table}

theorem equalCell (lt : t.Layout s) (lu : u.Layout s) (size : t.log = u.log)
    (source : t.source s = u.source s) : SameCell t u s := by
  intro i b h
  obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp (Table.source_mem h)
  have before := lt.2.2 _ (List.getElem?_eq_some_iff.mp hit).choose i hit
  rw [source] at hit
  have after := lu.2.2 _ (List.getElem?_eq_some_iff.mp hit).choose i hit
  rw [before,Table.split,source,size] at h
  rw [← h]
  exact after

theorem edge {x y : Nat} {bs : Bits}
    (same : SameCell t u s) (transition : t.Edge x s y bs) : u.Edge x s y bs := by
  obtain ⟨b,hit,price⟩ := transition
  exact ⟨b,same _ _ hit,price⟩

theorem transport {i j : Nat} {ws : List Nat} {bs : Bits} (ok : Dual t i j bs ws)
    (equal : ∀ v ∈ ws, SameCell t u v) : Dual u i j bs ws := by
  induction ok with
  | @final i j c d bs l r last =>
    have h := equal c.symbol List.mem_cons_self
    have g := equal d.symbol (by simp)
    exact .final (c := c) (d := d) (h _ _ l) (g _ _ r) last
  | next e _ ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp equal
    exact .next (edge head e) (ih tail)

theorem preserve {ws : List Nat} {raw : Bytes} (ok : DuoPayload t ws raw)
    (size : t.log = u.log) (equal : ∀ v ∈ ws, SameCell t u v) : DuoPayload u ws raw := by
  obtain ⟨cap,i,j,a,b,data,left,right,h,eq⟩ := ok
  rw [size] at left right
  exact ⟨cap,i,j,a,b,data,left,right,transport h equal,eq⟩

end RCompress.Zstd.Huffman.Reduction
