import RCompress.Formats.Shared.Direct

namespace RCompress.Shared.Split
open Wire Brotli Uniform Shared.One

def headerBits (last : Bool) (n : Nat) :=
  if last then finalHeader n
  else [false] ++ low 2 (extra n) ++ low (16+4*extra n) (n-1) ++ [false]

theorem coded_header {n : Nat} (lo : 0 < n) (hi : n ≤ 16777216) (last : Bool) :
    header.accepts ⟨last,.coded n⟩ (headerBits last n) := by
  cases last with
  | true => exact final_ok lo hi
  | false =>
    apply accept_of_run
    have size : extra n < 3 := by unfold extra;grind
    have fit : n-1 < 2^(16+4*extra n) := by
      unfold extra; split <;> try omega
      split <;> omega
    have valid : ¬(extra n ≠ 0 ∧ n-1 < 2^(12+4*extra n)) := by
      unfold extra; split <;> try omega
      split <;> omega
    simp [header,details,headerBits,readLow_emit (by omega : extra n < 2^2),
      readLow_emit fit,Nat.ne_of_lt size,valid,Nat.sub_add_cancel lo]

def coded (last : Bool) (d len size : Nat) (data : Bits) :=
  headerBits last size ++ (triple false 0 (q len) (tag d) ++ data)

def single (last : Bool) (d len : Nat) := coded last d len len (entry d len)

variable {d n len r : Nat} {e : Environment} {h next : History} {data : Bits}

theorem block (last : Bool) (pos : Nat) (regular : e.large = false)
    (inside : 0 < d) (cap : d ≤ 67108860) (legal : (q len).Valid)
    (lo : 0 < n) (hi : n ≤ 16777216) (spec : Body e (code d len) {} h n next data) :
    MetaBlock e pos h last next (coded last d len n data) := by
  have head := triple_read false 0 legal (show tag d < distanceSize false
    from (ordinary inside cap).1)
  have book : (coding e.large).accepts ({},code d len) (triple false 0 (q len) (tag d)) := by
    rw [regular];exact head
  exact .block (coded_header lo hi last) (.commands ⟨_,_,_,_,book,spec,rfl⟩)

theorem Step.block (s : Step e h d len next) (regular : e.large = false)
    (last : Bool) (pos : Nat) : MetaBlock e pos h last next (Split.single last d len) :=
  Split.block last pos regular s.pos s.cap (valid s.lo s.hi)
    (Nat.lt_of_lt_of_le (by decide) s.lo) s.hi s.single

def together (d r : Nat) := coded true d d (d+r) (entry d d ++ entry d r)

def apart (d r : Nat) := single false d d ++ single true d r

def sameTag (d r : Nat) := tagOf (q d) = tagOf (q r)

instance (d r : Nat) : Decidable (sameTag d r) := by unfold sameTag;infer_instance

def pair (d r : Nat) := if sameTag d r then together d r else apart d r

theorem code_eq (same : sameTag d r) : code d d = code d r := by
  unfold sameTag at same
  simp only [code,books,same]

theorem apart_valid {out : History} (first : Step e {} d d h) (second : Step e h d r out)
    (regular : e.large = false) (pos : Nat) :
    Sequence e pos {} out (apart d r) :=
  .more (first.block regular false _) (.last (second.block regular true _))

theorem together_valid {out : History} (first : Step e {} d d h) (second : Step e h d r out)
    (regular : e.large = false) (pos : Nat) (total : d+r ≤ 16777216) (same : sameTag d r) :
    Sequence e pos {} out (together d r) := by
  have body := second.single
  rw [← code_eq same] at body
  exact .last (block true pos regular first.pos first.cap (valid first.lo first.hi)
    (by have := first.pos;omega) total (first.prepend body))

def win (d : Nat) : Window := if d ≤ 65520 then ⟨16,false⟩ else ⟨24,false⟩

theorem wb (d : Nat) : (window true).accepts (win d) (win d).wire := by
  have valid : (win d).Valid true := by unfold win;split <;> simp [Window.Valid]
  have read := window_read valid []
  rw [List.append_nil] at read
  exact accept_of_run read

theorem capacity (d : Nat) (cap : d ≤ 16777200) : d ≤ (win d).size := by
  unfold win
  split
  · assumption
  · exact cap

theorem regular (d : Nat) : (win d).large = false := by unfold win;split <;> rfl

def packPair (d r : Nat) := pack ((win d).wire ++ pair d r)

theorem pair_spec (ctx : ContextTables) (src : Sources) (lo : 2 ≤ d)
    (inside : d ≤ src.lz.size) (cap : d ≤ 16777200) (more : 2 ≤ r)
    (total : d+r ≤ 16777216) :
    Stream ctx src true (packPair d r) (LZ.periodic src.lz.toList d (d+r)) := by
  let e := environment ctx src (win d)
  let h := seeded src.lz d
  have first : Step e {} d d h := init e lo inside (by omega)
  have second : Step e h d r (grow h d r) :=
    follow e h first.pos first.cap (by rw [first.size]; omega) (capacity d cap) more (by omega)
  refine ⟨_,_,pair d r,_,wb d,?_,(grown _ first.pos inside r).symm,unpack_pack _⟩
  unfold pair
  split
  next same => exact together_valid first second (regular d) _ total same
  next => exact apart_valid first second (regular d) _

end RCompress.Shared.Split
