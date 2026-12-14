import RCompress.Prefix.MassSubset
import RCompress.Formats.Deflate.Dynamic

namespace RCompress.Deflate.Dynamic.Floor
open PrefixCode Wire

/-- Direct positive, repeat, long zero and short zero code prices.
    Zero price means an absent leaf. -/
structure Prices where
  pos : Nat
  rep : Nat
  big : Nat
  small : Nat
  deriving Repr, DecidableEq

def atIndex (m : Metadata) (i : Nat) := width (scatter m.fields) i

def quote (m : Metadata) (i : Nat) :=
  if atIndex m i = 0 then 8 else atIndex m i

def choices := (List.range 15).map (·+1)

def leaf (m : Metadata) := choices.minOn (quote m) (by decide)
def digit (m : Metadata) := [0,17].minOn (quote m) (by decide)

def prices (m : Metadata) : Prices :=
  ⟨atIndex m (leaf m),atIndex m 16,atIndex m 18,atIndex m (digit m)⟩

def Prices.fits (p : Prices) :=
  scaledUnit 7 p.pos + scaledUnit 7 p.rep + scaledUnit 7 p.big + scaledUnit 7 p.small ≤ 128

theorem domain (i : Nat) : i ∈ choices ↔ 0 < i ∧ i < 16 := by
  simp only [choices,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨_,_,rfl⟩;omega
  · intro h;exact ⟨i-1,by omega,by omega⟩

theorem capacity (m : Metadata) : (prices m).fits := by
  have left := (domain (leaf m)).mp List.minOn_mem
  have right : digit m = 0 ∨ digit m = 17 := by
    have e : digit m ∈ [0,17] := List.minOn_mem
    simpa using e
  have ne : [leaf m,16,18,digit m].Nodup := by simp;omega
  have indices : ∀ i ∈ [leaf m,16,18,digit m], i < (scatter m.fields).length := by
    simp [scatter];omega
  have cap := portion m.safe ne indices
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap
  simp only [Prices.fits,prices,atIndex]
  omega

variable {m : Metadata} {i : Nat}

theorem shortest {js : List Nat} (e : i ∈ js) (on : m.alphabet.active i) :
    0 < atIndex m (js.minOn (quote m) (List.ne_nil_of_mem e)) ∧
      atIndex m (js.minOn (quote m) (List.ne_nil_of_mem e)) ≤ atIndex m i := by
  have cmp := List.apply_minOn_le_of_mem (f := quote m) e
  have live : 0 < atIndex m i := on
  have hi : atIndex m i ≤ 7 := by
    rw [atIndex,width]
    cases h : (scatter m.fields)[i]? with
    | none => exact Nat.zero_le _
    | some w => exact m.safe.2 _ (List.mem_of_getElem? h)
  by_cases present : atIndex m (js.minOn (quote m) (List.ne_nil_of_mem e)) = 0
  · rw [quote,ite_eq_left present,quote,ite_eq_right (by omega)] at cmp;omega
  · rw [quote,ite_eq_right present,quote,ite_eq_right (by omega)] at cmp;omega

theorem active {bits : Bits} (code : m.alphabet.shape i bits) :
    0 < atIndex m i ∧ bits.length = atIndex m i := by
  obtain ⟨ok,rfl⟩ := m.alphabet.encoding.mp code
  exact ⟨ok,book_size ..⟩

end RCompress.Deflate.Dynamic.Floor
