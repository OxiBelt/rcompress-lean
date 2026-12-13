import RCompress.Formats.Zstd.Dict.DictEnvelope
import RCompress.Formats.Zstd.Dict.DictFlat

namespace RCompress.Zstd.Dict
open Wire FSE

theorem columnSize {c : Seq.Column} {t : Table} {a : Bytes}
    (read : Seq.ColumnSpec c none 2 t a) : t.cells.size = 2^t.log := by
  cases read with
  | normalized => exact build_size ..

theorem Sends.sized {s : Spelling} {t : Tables} (ok : Sends s t) : Seq.TablesSized t.seq :=
  ⟨columnSize ok.literalLengths,columnSize ok.offsets,columnSize ok.matchLengths⟩

/-- Repeat all three dictionary tables, with no column descriptions. -/
def repeatSection (ts : Seq.Tables) (qs : List Sequence) : Option Bytes := do
  if qs = [] then return [0]
  if qs.length < 98048 then
    let bits ← Seq.encodePayload ts qs
    return Seq.writeAmount qs.length ++ [252] ++ bits
  else none

theorem repeated {ts : Seq.Tables} {qs : List Sequence} {bs : Bytes} (size : Seq.TablesSized ts)
    (ok : repeatSection ts qs = some bs) :
    Seq.Section (some ts) qs (some ts) bs := by
  rw [repeatSection] at ok;split at ok
  next empty =>
    subst qs;cases ok
    exact .none (.small (by decide) ⟨rfl,rfl⟩)
  next ne =>
    split at ok
    next fit =>
      obtain ⟨bits,enc,finish⟩ := Option.bind_eq_some_iff.mp ok
      cases finish
      have hdr : Seq.TablesSpec (some ts) ts [252] :=
        .tables (l := 3) (o := 3) (m := 3) (flags := [252]) (a := []) (b := []) (c := [])
          (by unfold Seq.Modes LEField;decide +kernel) (.keep rfl) (.keep rfl) (.keep rfl)
      exact .some (List.length_pos_iff.mpr ne) (Seq.amount_spec fit) hdr (Seq.encodePayload_valid size enc)
    next => contradiction

def holds (b : Huffman.Book) (xs : Bytes) :=
  xs.all fun x => 0 < PrefixCode.width b.widths x.toNat

theorem holds_iff {b : Huffman.Book} {xs : Bytes} :
    holds b xs = true ↔ Huffman.Supported b.alphabet xs := by
  simp only [holds,List.all_eq_true,decide_eq_true_eq]
  rfl

inductive Use
  | store
  | reuse (four : Bool)
  deriving Repr,BEq

def pool (b : Huffman.Book) (mode : Use) (xs : Bytes) : Option Bytes :=
  match mode with
  | .store => some (Literals.store xs)
  | .reuse four =>
    if holds b xs && b.depth ≤ 11 then
      let data := Literals.packStreams b four xs
      if Literals.Encodable xs.length data.length four then
        some (Literals.header 3 xs.length data.length four ++ data)
      else none
    else none

theorem sent {b : Huffman.Book} {mode : Use} {xs bs : Bytes}
    (size : xs.length ≤ 131072) (ok : pool b mode xs = some bs) :
    Literals.Section (some b) xs (some b) bs := by
  cases mode with
  | store => cases ok;exact Literals.store_spec _ size
  | reuse four =>
    rw [pool] at ok
    split at ok
    next good =>
      simp only [Bool.and_eq_true] at good
      obtain ⟨live,short⟩ := good
      dsimp only at ok
      split at ok
      next fit =>
        cases ok
        exact Literals.reuse_spec (of_decide_eq_true short) (holds_iff.mp live) size fit
      next => contradiction
    next => contradiction

end RCompress.Zstd.Dict
