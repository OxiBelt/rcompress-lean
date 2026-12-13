import RCompress.Cost.DriverCredit

namespace RCompress.Zstd.Incremental
open RCompress.Zstd.Seq FSE

def TreeFit (prior : Option Huffman.Book) :=
  ∀ b, prior = some b → b.widths.length ≤ 256 ∧ b.depth ≤ 11

def TablesFit (prior : Option Tables) :=
  ∀ ts, prior = some ts →
    ts.ll.cells.size ≤ 512 ∧ ts.off.cells.size ≤ 256 ∧ ts.ml.cells.size ≤ 512

def Limited (t : Tracks) := TreeFit t.tree ∧ TablesFit t.tables

theorem freshFit {b : Huffman.Book} {raw : Bytes} (ok : Huffman.BookSpec b raw) :
    TreeFit (some b) := by
  obtain ⟨_,_,good⟩ := ok
  intro x eq
  cases eq
  exact ⟨good.capacity.2.2,good.2.1⟩

theorem treeFit {prior next : Option Huffman.Book} {out bytes : Bytes}
    (ok : Literals.Section prior out next bytes) (before : TreeFit prior) : TreeFit next := by
  cases ok with
  | block _ _ content =>
    cases content with
    | raw | run | reuse => exact before
    | fresh _ spec _ => exact freshFit spec

theorem tableFit {col : Column} {prior : Option Table} {mode : Nat} {t : Table} {bs : Bytes}
    (ok : ColumnSpec col prior mode t bs)
    (init : col.predefined.cells.size ≤ 2^col.logMax)
    (old : ∀ z, prior = some z → z.cells.size ≤ 2^col.logMax) :
    t.cells.size ≤ 2^col.logMax := by
  cases ok with
  | predefined => exact init
  | keep same => exact old _ same
  | rle => exact Nat.two_pow_pos _
  | normalized _ good =>
    rw [build_size]
    exact Nat.pow_le_pow_right (by decide) good.valid.2.2.1

theorem firstLL : ll.predefined.cells.size ≤ 2^ll.logMax := by
  rw [ll,llTable,build_size];decide

theorem firstOF : ofc.predefined.cells.size ≤ 2^ofc.logMax := by
  rw [ofc,ofTable,build_size];decide

theorem firstML : ml.predefined.cells.size ≤ 2^ml.logMax := by
  rw [ml,mlTable,build_size];decide

theorem tablesFit {prior next : Option Tables} {qs : List Sequence} {bytes : Bytes}
    (ok : Seq.Section prior qs next bytes) (before : TablesFit prior) : TablesFit next := by
  cases ok with
  | none => exact before
  | some _ _ header _ =>
    intro ts eq
    cases eq
    cases header with
    | tables _ l o m =>
      refine ⟨tableFit l firstLL ?_,tableFit o firstOF ?_,tableFit m firstML ?_⟩
      · intro _ hit
        obtain ⟨_,old,rfl⟩ := Option.map_eq_some_iff.mp hit
        exact (before _ old).1
      · intro _ hit
        obtain ⟨_,old,rfl⟩ := Option.map_eq_some_iff.mp hit
        exact (before _ old).2.1
      · intro _ hit
        obtain ⟨_,old,rfl⟩ := Option.map_eq_some_iff.mp hit
        exact (before _ old).2.2

theorem limited {c : Context} {s t : Tracks} {h out : Bytes} {b : Block}
    (ok : Part c s h b out t) (prior : Limited s) : Limited t := by
  cases ok with
  | raw => exact prior
  | coded _ _ lit seq _ _ => exact ⟨treeFit lit prior.1,tablesFit seq prior.2⟩

theorem formatted {rule : WindowRule} {xs : Bytes} {d : Dictionary} (ok : Formatted rule d xs) :
    Limited d.tracks := by
  cases ok with
  | dict _ _ _ tree off ml ll _ _ _ _ =>
    refine ⟨freshFit tree,?_⟩
    intro ts eq;cases eq
    exact ⟨tableFit ll firstLL (by simp),tableFit off firstOF (by simp),tableFit ml firstML (by simp)⟩

theorem blank : Limited noTracks := by simp [Limited,noTracks,TreeFit,TablesFit]

theorem raw {xs : Bytes} {d : Dictionary} (ok : rawDictionary xs = some d) :
    Limited d.tracks := by rw [(raw_dictionary_iff.mp ok).2];exact blank

end RCompress.Zstd.Incremental
