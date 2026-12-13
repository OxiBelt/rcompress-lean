import RCompress.Formats.Brotli.Store

namespace RCompress.Brotli.Meta
open Wire

def width (n : Nat) :=
  if n = 0 then 0 else if n ≤ 256 then 1 else if n ≤ 65536 then 2 else 3

def sizeBits (n : Nat) := false :: (low 2 (width n) ++ low (8*width n) (n-1))

def opening (last : Bool) (n : Nat) :=
  (if last then [true,false] else [false]) ++ (low 2 3 ++ sizeBits n)

def chunk (last : Bool) (pos : Nat) (xs : Bytes) :=
  let init := opening last xs.length
  init ++ (List.replicate (padding (pos+init.length)) false ++ unpack xs)

variable {xs : Bytes} {n : Nat}

theorem canonical (pos : 0 < n) (fit : n ≤ 16777216) :
    0 < width n ∧ width n < 4 ∧ n-1 < 2^(8*width n) ∧
      ¬(width n > 1 ∧ n-1 < 2^(8*(width n-1))) := by
  unfold width;split <;> first | omega | split <;> first | omega | split <;> omega

theorem field (fit : n ≤ 16777216) (rest : Bits) :
    skipped.run (sizeBits n ++ rest) = some (n,rest) := by
  by_cases empty : n = 0
  · subst n;rfl
  obtain ⟨positive,small,large,strict⟩ := canonical (Nat.pos_of_ne_zero empty) fit
  simp [sizeBits,skipped,Grammar.run_bind,Grammar.bit,Grammar.field,
    readLow_emit (show width n < 2^2 from small),readLow_emit large,strict,
    Nat.ne_of_gt positive,Nat.sub_add_cancel (Nat.pos_of_ne_zero empty)]

theorem header_ok (last : Bool) (fit : n ≤ 16777216) :
    header.accepts ⟨last,.metadata n⟩ (opening last n) := by
  apply accept_of_run
  have read := field fit []
  rw [List.append_nil] at read
  cases last <;> simp [opening,header,details,Grammar.run_bind,Grammar.bit,Grammar.field,
    readLow_emit (by decide : 3 < 2^2),read]

theorem valid (last : Bool) (pos : Nat) (e : Environment) (h : History)
    (fit : xs.length ≤ 16777216) :
    MetaBlock e pos h last h (chunk last pos xs) :=
  .block (header_ok last fit) (.skip (raw := xs) ⟨rfl,rfl⟩)

end RCompress.Brotli.Meta
