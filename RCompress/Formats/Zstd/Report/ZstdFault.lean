import RCompress.Formats.Zstd.StreamSeries

namespace RCompress.Zstd.Report
open Wire Incremental

inductive Fault where
  | empty
  | incompleteHeader
  | incompleteBlock
  | incompleteChecksum
  | opening
  | block
  | window (requested limit : Nat)
  | reserved (id : Nat)
  | missing (id : Nat)
  | dictionary (asked found : Nat)
  | literalHeader
  | literalSize (declared minimum : Nat)
  | literalData
  | sequences
  | offset (value : Nat)
  | unavailable (distance history : Nat)
  | distance (distance window : Nat)
  | shortPool (requested available : Nat)
  | blockLimit (needed limit : Nat)
  | output (needed left : Nat)
  | length (stated actual : Nat)
  | checksum (computed received : Nat)
  deriving Repr, DecidableEq, BEq

def Fault.code : Fault → String
  | .empty => "ZSTD_EMPTY"
  | .incompleteHeader => "ZSTD_SHORT_HEADER"
  | .incompleteBlock => "ZSTD_SHORT_BLOCK"
  | .incompleteChecksum => "ZSTD_SHORT_CHECKSUM"
  | .opening => "ZSTD_FRAME_HEADER"
  | .block => "ZSTD_BLOCK_HEADER"
  | .window .. => "ZSTD_WINDOW_LIMIT"
  | .reserved .. => "ZSTD_UNREGISTERED_DICTIONARY"
  | .missing .. => "ZSTD_MISSING_DICTIONARY"
  | .dictionary .. => "ZSTD_WRONG_DICTIONARY"
  | .literalHeader => "ZSTD_LITERAL_HEADER"
  | .literalSize .. => "ZSTD_LITERAL_SIZE"
  | .literalData => "ZSTD_LITERAL_DATA"
  | .sequences => "ZSTD_SEQUENCES"
  | .offset .. => "ZSTD_OFFSET_VALUE"
  | .unavailable .. => "ZSTD_MISSING_HISTORY"
  | .distance .. => "ZSTD_DISTANCE"
  | .shortPool .. => "ZSTD_SHORT_LITERAL_POOL"
  | .blockLimit .. => "ZSTD_BLOCK_EXPANSION"
  | .output .. => "ZSTD_OUTPUT_LIMIT"
  | .length .. => "ZSTD_CONTENT_SIZE"
  | .checksum .. => "ZSTD_CHECKSUM"

def Fault.detail : Fault → String
  | .empty => "Expected a Zstandard or skippable frame."
  | .incompleteHeader => "Input ended inside a frame header or skippable payload."
  | .incompleteBlock => "Input ended before the last block was complete."
  | .incompleteChecksum => "Input ended in the frame checksum."
  | .opening => "Invalid magic number or reserved frame-header data."
  | .block => "Invalid block type or length for this window."
  | .window n k => s!"Frame requests a {n}-byte window. Policy permits {k} bytes."
  | .reserved n => s!"Public use of dictionary ID {n} requires registration."
  | .missing n => s!"Dictionary ID {n} is unavailable."
  | .dictionary n v => s!"Frame requests dictionary ID {n}. Received ID {v}."
  | .literalHeader => "Invalid literal section header."
  | .literalSize n k => s!"Literal payload declares {n} bytes. It requires at least {k}."
  | .literalData => "Invalid literal stream or missing Huffman tree."
  | .sequences => "Invalid sequence section, lengths or entropy tables."
  | .offset n => s!"Offset value {n} does not resolve to a positive distance."
  | .unavailable n k => s!"Distance {n} exceeds the available {k} bytes of history."
  | .distance n w => s!"Distance {n} violates the selected history rule at window {w}."
  | .shortPool n k => s!"Sequence requests {n} literals. Only {k} are available."
  | .blockLimit n k => s!"Block requires at least {n} output bytes. Its limit is {k}."
  | .output n k => s!"Block requires at least {n} output bytes. Remaining allowance is {k}."
  | .length n k => s!"Frame declares {n} output bytes and produced {k}."
  | .checksum n k => s!"Computed checksum {n} differs from the stored value {k}."

def Fault.message (e : Fault) := e.code ++ " " ++ e.detail

abbrev Result := Except Fault

def require {α : Type} (fault : Fault) : Option α → Result α
  | none => .error fault
  | some x => .ok x

theorem bind {α β : Type} (x : Result α) (f : α → Result β) :
    (x >>= f).toOption = x.toOption.bind (fun a => (f a).toOption) := by cases x <;> rfl

theorem erased {α : Type} (fault : Fault) (o : Option α) :
    (require fault o).toOption = o := by cases o <;> rfl

theorem lifted {α : Type} (y : Result α) (x : α) :
    y = .ok x ↔ y.toOption = some x := by cases y <;> simp [Except.toOption]

end RCompress.Zstd.Report
