import RCompress.Formats.Brotli.Compressed
import RCompress.Formats.Deflate.Stored

namespace RCompress.Brotli
open Wire

structure Window where
  bits : Nat
  large : Bool
  deriving Repr, BEq, DecidableEq

def Window.size (w : Window) := 2^w.bits - 16

def window (shared : Bool) : Grammar Window := do
  if ← Grammar.bit then
    let primary ← Grammar.field 3
    if primary ≠ 0 then return ⟨primary+17,false⟩
    let secondary ← Grammar.field 3
    if secondary = 0 then return ⟨17,false⟩
    if secondary ≠ 1 then return ⟨secondary+8,false⟩
    if shared then
      let reserved ← Grammar.bit
      let w ← Grammar.field 6
      if reserved = false ∧ 10 ≤ w ∧ w ≤ 62 then return ⟨w,true⟩
      else Grammar.reject
    else Grammar.reject
  else return ⟨16,false⟩

def Window.Valid (shared : Bool) (w : Window) :=
  10 ≤ w.bits ∧ if w.large then shared = true ∧ w.bits ≤ 62 else w.bits ≤ 24

def Window.wire (w : Window) :=
  if w.large then [true,false,false,false,true,false,false,false] ++ low 6 w.bits
  else if w.bits = 16 then [false]
  else if w.bits = 17 then [true,false,false,false,false,false,false]
  else if w.bits < 16 then [true,false,false,false] ++ low 3 (w.bits-8)
  else true :: low 3 (w.bits-17)

theorem window_read {shared : Bool} {w : Window} (ok : Window.Valid shared w) (tail : Bits) :
    (window shared).run (w.wire ++ tail) = some (w,tail) := by
  rcases w with ⟨n,large⟩
  cases large with
  | false =>
    simp only [Window.Valid,Bool.false_eq_true,↓reduceIte] at ok
    by_cases a : n = 16
    · subst n; rfl
    by_cases b : n = 17
    · subst n; rfl
    by_cases small : n < 16
    · have fit : n-8 < 2^3 := by omega
      have first (r : Bits) : readLow 3 (false::false::false::r) = some (0,r) := rfl
      simp only [Window.wire,Bool.false_eq_true,↓reduceIte,a,b,small,
        List.cons_append,List.nil_append,window,Grammar.run_bind,Grammar.run_field,
        Grammar.run_bit,Option.bind_some,first,ne_eq,not_true_eq_false,
        readLow_emit fit,show n-8 ≠ 0 by omega,show n-8 ≠ 1 by omega,not_false_eq_true,
        Grammar.run_pure,Nat.sub_add_cancel (by omega : 8 ≤ n)]
    · have fit : n-17 < 2^3 := by omega
      simp only [Window.wire,Bool.false_eq_true,↓reduceIte,a,b,small,List.cons_append,
        window,Grammar.run_bind,Grammar.run_field,Grammar.run_bit,Option.bind_some,
        readLow_emit fit,ne_eq,show n-17 ≠ 0 by omega,not_false_eq_true,Grammar.run_pure,
        Nat.sub_add_cancel (by omega : 17 ≤ n)]
  | true =>
    simp only [Window.Valid,↓reduceIte] at ok
    obtain ⟨lo,rfl,hi⟩ := ok
    have start (r : Bits) : readLow 3 (false::false::false::r) = some (0,r) := rfl
    have ext (r : Bits) : readLow 3 (true::false::false::r) = some (1,r) := rfl
    have fit : n < 2^6 := by omega
    simp [Window.wire,window,start,ext,readLow_emit fit,lo,hi]

theorem window_valid {shared : Bool} {w : Window} {bs tail : Bits}
    (got : (window shared).run bs = some (w,tail)) : Window.Valid shared w := by
  simp only [window,Grammar.run_bind] at got
  obtain ⟨⟨b,r⟩,_,more⟩ := Option.bind_eq_some_iff.mp got
  cases b with
  | false => cases more; exact ⟨by decide,show 16 ≤ 24 by decide⟩
  | true =>
    simp only [↓reduceIte,Grammar.run_bind,Grammar.run_field] at more
    obtain ⟨⟨primary,_⟩,h,rest⟩ := Option.bind_eq_some_iff.mp more
    have fit := (readLow_iff.mp h).1
    dsimp only at rest
    split at rest
    · cases rest; simp [Window.Valid]; omega
    · simp only [Grammar.run_bind,Grammar.run_field] at rest
      obtain ⟨⟨secondary,_⟩,s,last⟩ := Option.bind_eq_some_iff.mp rest
      have bound := (readLow_iff.mp s).1
      dsimp only at last
      split at last
      · cases last; exact ⟨by decide,show 17 ≤ 24 by decide⟩
      split at last
      · cases last; simp [Window.Valid]; omega
      split at last
      next yes =>
        simp only [Grammar.run_bind,Grammar.run_field] at last
        obtain ⟨_,_,q⟩ := Option.bind_eq_some_iff.mp last
        obtain ⟨⟨_,_⟩,_,endEq⟩ := Option.bind_eq_some_iff.mp q
        dsimp only at endEq
        split at endEq
        next gate => cases endEq; exact ⟨gate.2.1,yes,gate.2.2⟩
        next => contradiction
      next => contradiction

inductive Kind where
  | done
  | metadata (n : Nat)
  | raw (n : Nat)
  | coded (n : Nat)
  deriving Repr, BEq, DecidableEq

structure Header where
  last : Bool
  kind : Kind
  deriving Repr, BEq, DecidableEq

def Header.size (h : Header) := match h.kind with
  | .raw n | .coded n => n
  | _ => 0

def skipped : Grammar Nat := do
  let reserved ← Grammar.bit
  if reserved then Grammar.reject else
    let n ← Grammar.field 2
    if n = 0 then return 0
    let x ← Grammar.field (8*n)
    if n > 1 ∧ x < 2^(8*(n-1)) then Grammar.reject else return x+1

def details (last : Bool) : Grammar Header := do
  let field ← Grammar.field 2
  if field = 3 then return ⟨last,.metadata (← skipped)⟩
  let x ← Grammar.field (16+4*field)
  if field ≠ 0 ∧ x < 2^(12+4*field) then Grammar.reject else
    if last then return ⟨true,.coded (x+1)⟩
    if ← Grammar.bit then return ⟨false,.raw (x+1)⟩
    else return ⟨false,.coded (x+1)⟩

def header : Grammar Header := do
  if ← Grammar.bit then
    if ← Grammar.bit then pure ⟨true,.done⟩ else details true
  else details false

theorem header_progress {h : Header} {bs : Bits} (ok : header.accepts h bs) :
    0 < bs.length := by
  have first := Grammar.run_append _ ok []
  cases bs with
  | nil => contradiction
  | cons => simp

def alignedLiteral (pos n : Nat) : Grammar Bytes where
  accepts xs bs :=
    xs.length = n ∧ bs = List.replicate (padding pos) false ++ unpack xs
  run bs := do
    let (fill,r) ← (Grammar.take (padding pos)).run bs
    if fill = List.replicate (padding pos) false then Deflate.Stored.readRaw n r else none
  correct := by
    intro bs xs tail
    constructor
    · intro e
      obtain ⟨⟨fill,r⟩,got,raw⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨_,⟨_,rfl⟩,rfl⟩ := (Grammar.run_iff ..).mp got
      dsimp only at raw
      split at raw
      next same =>
        obtain ⟨len,rfl⟩ := Deflate.Stored.raw_iff.mp raw
        exact ⟨_,⟨len,rfl⟩,by rw [same,List.append_assoc]⟩
      next => contradiction
    · rintro ⟨_,⟨len,rfl⟩,rfl⟩
      rw [List.append_assoc]
      exact Option.bind_eq_some_iff.mpr
        ⟨(_,unpack xs ++ tail),(Grammar.run_iff ..).mpr ⟨_,⟨List.length_replicate,rfl⟩,rfl⟩,
          by simp only [↓reduceIte]; exact Deflate.Stored.raw_iff.mpr ⟨len,rfl⟩⟩

end RCompress.Brotli
