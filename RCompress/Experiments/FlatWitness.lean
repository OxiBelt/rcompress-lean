import RCompress.Cost.FlatBound
import RCompress.Formats.Brotli.Fill

namespace RCompress.Brotli.Run.FlatBook
open Wire PrefixCode

def ws := List.replicate 256 8

theorem filled : Fits ws 15 ∧ used ws 15 = 32768 := by decide +kernel

def book : Code := .regular (fastBook .shorterFirst ws filled.1)

theorem flat : Flat book := by
  intro i live
  have width8 : width ws i = 8 := by
    rw [width,ws,List.getElem?_replicate_of_lt live];rfl
  change 0 < width ws i ∧ (word .shorterFirst ws i).length = 8
  rw [book_size,width8];simp

theorem close : Closed ws := by unfold Closed ws;rw [List.getLast?_replicate];decide

theorem ready : complete 15 ws = some book := by
  have eq : used ws 15 = 2^15 := filled.2
  rw [complete,dite_eq_left filled.1,ite_eq_left eq];rfl

def framed (cl : Code) (es : List Nat) (ops : List Op) :=
  low 2 3 ++ (fields es ++ encode cl ops)

theorem materialize {es : List Nat} {cl : Code} {ops : List Op} {t : Repetition}
    (initial : (lengthCode 3).run (fields es) = some (cl,[]))
    (ok : Expands {} ops ws t) (on : Supported cl ops) :
    (prefixCode 256).accepts book (framed cl es ops) := by
  have letters := ok.read on (k := 256) (by rw [ws,List.length_replicate];exact Nat.le_refl _) close []
  rw [mass_eq filled.1.2,filled.2,List.append_nil] at letters
  have start := (lengthCode 3).run_append (accept_of_run initial) (encode cl ops)
  apply accept_of_run
  simp only [prefixCode,Grammar.run_bind,Grammar.run_field,framed,
    readLow_emit (by decide : 3 < 2^2),Option.bind_some,show ¬3 = 1 by decide,↓reduceIte,
    complex,start,letters,Grammar.requireSome,ready,Grammar.run_pure]

/-- All 256 equal widths can be emitted with zero body bits. -/
def singles := (clOrder.drop 3).map fun s => if s = 8 then 3 else 0
def directHeader := low 2 3 ++ fields singles

theorem directForm : (prefixCode 256).accepts book directHeader ∧ directHeader.length = 32 := by
  have active : Supported (.single 8) (direct 8 256) := by
    intro a hit
    have eq := List.eq_of_mem_replicate (by exact hit : a ∈ List.replicate 256 (Op.mk 8 0))
    subst a;rfl
  have start : (lengthCode 3).run (fields singles) = some (.single 8,[]) := by rfl
  have result := materialize start (direct_ok {} 256 (by decide : 8 ≤ 15)) active
  have none (n : Nat) : encode (.single 8) (direct 8 n) = [] := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [direct,List.replicate_succ]
      exact ih
  rw [framed,none,List.append_nil] at result
  exact ⟨result,by decide +kernel⟩

/-- HSKIP = 3. Place four depth-three fillers before the width-one
    repeat, deliberately using code points that are never emitted. -/
def entries : List Nat := [3,3,3,3,0,1]
def auxLengths := placeLengths (List.replicate 3 0 ++ entries)
theorem auxOK : Fits auxLengths 5 := by decide +kernel
def aux : Code := .regular (fastBook .shorterFirst auxLengths auxOK)
def repeated := chain 8 (digits 4 256)
def optimalHeader := framed aux entries repeated

theorem compressed : (prefixCode 256).accepts book optimalHeader := by
  have start : (lengthCode 3).run (fields entries) = some (aux,[]) := by rfl
  have valid := chain_ok (r := {}) (w := 8) (by decide) (by decide)
    (fun _ => rfl) (digits_spec (by decide) 256 (by decide))
  have active : Supported aux repeated := by
    intro a m
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
    change 0 < width auxLengths 16
    decide +kernel
  exact materialize start valid active

theorem size : optimalHeader.length = 28 := by decide +kernel

theorem best {c : Code} {xs : Bits} (all : Flat c) (ok : (prefixCode 256).accepts c xs) :
    optimalHeader.length ≤ xs.length := by rw [size];exact flat_minimum all ok

end RCompress.Brotli.Run.FlatBook
