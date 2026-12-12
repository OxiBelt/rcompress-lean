import RCompress.Formats.Container.Directory

namespace RCompress.Container
open Wire ByteGrammar

/-- A header spelling is retained for exact directory checks. Content
    holds compressed bytes until the resource resolver is run. -/
inductive Piece where
  | padding (length : Nat)
  | content (header : Header) (spelling payload : Bytes)
  | directory (value : Directory)
  | footer (value : Footer)
  deriving Repr, BEq, DecidableEq

namespace Piece

inductive Word : Piece → Bytes → Prop where
  | padding (n : Nat) : Word (.padding n) (List.replicate n 0)
  | content {h a} (b : Bytes) : Header.parser.accepts h a → Word (.content h a b) (a ++ b)
  | directory {d a} : Directory.Word d a → Word (.directory d) (9::a)
  | footer {f a} : Footer.Word f a → Word (.footer f) (10::a)

def put : Piece → Bytes
  | .padding n => List.replicate n 0
  | .content _ a b => a ++ b
  | .directory v => 9 :: v.put
  | .footer v => 10 :: v.put

def Valid : Piece → Prop
  | .padding _ => True
  | .content h a _ => Header.parser.accepts h a
  | .directory d => d.Valid
  | .footer f => f.Valid

def item (h : Header) (payload : Bytes) : Piece := .content h h.put payload

theorem item_valid {h : Header} (ok : h.Valid) (payload : Bytes) : (item h payload).Valid :=
  Header.written ok

theorem Word.valid {v xs} (ok : Word v xs) : v.Valid := by
  cases ok with
  | padding => trivial
  | content _ h => exact h
  | directory d => exact d.valid.1
  | footer f => exact f.valid.1

theorem written {v : Piece} (ok : v.Valid) : Word v v.put := by
  cases v with
  | padding n => exact .padding n
  | content _ _ _ => exact .content _ ok
  | directory d => exact .directory (Directory.written ok)
  | footer f => exact .footer (Footer.written ok)

def parse : Bytes → Option Piece
  | [] => some (.padding 0)
  | tag :: rest =>
    if tag = 0 then
      if rest.all (· == 0) then some (.padding (rest.length+1)) else none
    else if tag = 9 then (Directory.parse rest).map Piece.directory
    else if tag = 10 then (Footer.parse rest).map Piece.footer
    else do
      let ((h,a),_,b) ← Header.parser.capture.run (tag::rest)
      return .content h a b

theorem sound {v : Piece} {bs : Bytes} (got : parse bs = some v) : Word v bs := by
  cases bs with
  | nil => cases got;exact .padding 0
  | cons tag rest =>
    rw [parse] at got
    split at got
    next z =>
      subst tag
      split at got
      next zero =>
        cases got
        have all : ∀ b ∈ rest, b = 0 := fun b hb => eq_of_beq (List.all_eq_true.mp zero b hb)
        have eq : 0::rest = List.replicate (rest.length+1) (0 : UInt8) :=
          List.eq_replicate_iff.mpr ⟨rfl,by simp;exact all⟩
        exact eq.symm ▸ Word.padding _
      next => contradiction
    split at got
    next dir =>
      subst tag
      obtain ⟨_,h,rfl⟩ := Option.map_eq_some_iff.mp got
      exact .directory (Directory.parse_iff.mp h)
    split at got
    next foot =>
      subst tag
      obtain ⟨_,h,rfl⟩ := Option.map_eq_some_iff.mp got
      exact .footer (Footer.parse_iff.mp h)
    next =>
      obtain ⟨⟨⟨h,a⟩,_,r⟩,head,eq⟩ := Option.bind_eq_some_iff.mp got
      cases eq
      obtain ⟨u,⟨valid,same⟩,_,front⟩ := run_iff.mp head
      dsimp only at valid same
      rw [same,front]
      exact .content _ valid

theorem Word.complete {v : Piece} {xs : Bytes} (ok : Word v xs) : parse xs = some v := by
  cases ok with
  | padding n =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [List.replicate_succ,parse]
      have valid : (List.replicate n (0 : UInt8)).all (· == 0) = true := by
        rw [List.all_eq_true]
        intro a h
        simp [(List.eq_of_mem_replicate h)]
      simp [valid]
  | directory d => simp [parse,Directory.parse_iff.mpr d]
  | footer f => simp [parse,Footer.parse_iff.mpr f]
  | @content h a b raw =>
    obtain ⟨_,start,_⟩ := Header.valid raw
    have bound := h.kind.range
    have capture : Header.parser.capture.accepts (h,a) a := ⟨raw,rfl⟩
    have read := emit capture b
    cases a with
    | nil => contradiction
    | cons tag rest =>
      have eq := Option.some.inj start
      have val : tag.toNat = h.kind.code := by
        rw [eq,UInt8.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
      rw [List.cons_append] at read ⊢
      simp only [parse,show tag ≠ 0 by intro e;rw [e] at val;simp at val;omega,
        show tag ≠ 9 by intro e;rw [e] at val;simp at val;omega,
        show tag ≠ 10 by intro e;rw [e] at val;simp at val;omega,
        ↓reduceIte,read,Option.bind_eq_bind,Option.bind_some,Option.pure_def]

theorem parse_iff {v : Piece} {xs : Bytes} : parse xs = some v ↔ Word v xs :=
  ⟨sound,Word.complete⟩

theorem roundtrip {v : Piece} (ok : v.Valid) : parse v.put = some v := (written ok).complete

end Piece
end RCompress.Container
