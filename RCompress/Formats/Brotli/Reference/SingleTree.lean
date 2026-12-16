import RCompress.Formats.Brotli.Reference.AddressCeiling

namespace RCompress.Brotli.Singleton
open Wire Encode

open Shared

def Choice.machine (c : Choice) := params c.window.large c.config
def Choice.tail (c : Choice) := c.index.tail c.machine
def Choice.tables (c : Choice) (n : Nat) : Coding :=
  ⟨c.machine,#[0],Array.replicate 64 0,Array.replicate 4 0,
    #[.single 0],#[.single (tagOf (One.q n))],#[.single c.index.code]⟩

def Choice.controls (c : Choice) : Bits :=
  [false,false,false] ++ low 2 c.config.1.val ++ low 4 c.config.2.val ++ List.replicate 4 false

def Choice.books (c : Choice) (n : Nat) :=
  c.controls ++ (Uniform.leaf 256 0 ++ (Uniform.leaf 704 (tagOf (One.q n)) ++
    Uniform.leaf c.machine.alphabet c.index.code))

theorem guard {c : Choice} {d : Nat} (h : c.Valid d) :
    distanceBookOK c.machine (.single c.index.code) = true := by
  have allowed : c.machine.allowed c.index.code := h.2.1
  have all : (List.range c.machine.alphabet).all
      (fun a => decide (c.machine.allowed a) || !active (.single c.index.code) a) = true := by
    apply List.all_eq_true.mpr
    intro a _
    by_cases hit : c.index.code = a
    · subst a;simp [allowed]
    · have no : ¬ active (.single c.index.code) a = true :=
        fun ok => hit ((active_iff ..).mp ok)
      simp [no]
  rw [distanceBookOK,all,Bool.or_true]

theorem alphabetCost (c : Choice) (n : Nat) :
    (c.books n).length = 43+field c.window.large c.config := by
  have controls : c.controls.length = 13 := by simp [Choice.controls,low_length]
  simp only [Choice.books,List.length_append,controls,Uniform.leaf_length,
    show alphabetBits 256 = 8 by rfl,show alphabetBits 704 = 10 by rfl]
  unfold Choice.machine field
  omega

theorem charged (c : Choice) (n : Nat) :
    c.window.wire.length+(c.books n).length+c.tail.length = 43+c.price := by
  simp only [alphabetCost,Choice.tail,Index.tail,low_length,Choice.machine,Choice.price,fee]
  omega

end RCompress.Brotli.Singleton
