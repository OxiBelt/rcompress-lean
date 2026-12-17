import RCompress.Formats.Brotli.Segmentation.HeaderLookup

namespace RCompress.Brotli.Segment

namespace Tile
open Lane

structure Token where
  outgoing : UInt8
  internal : UInt8
  deriving Repr, DecidableEq, BEq, Inhabited

def make (c : Nat) : Token :=
  ⟨codes[c]?.getD 0,UInt8.ofNat (address c)⟩

def Token.ends (t : Token) := (exits[t.outgoing.toNat]?.getD 0).toNat
def Token.starts (t : Token) := decode (patterns[t.internal.toNat]?.getD 0).toNat

def Token.transfer (t : Token) : Rewrite → Nat
  | .ferment => t.ends%27
  | .shift _ => t.ends/27

def Token.flags (t : Token) (op : Rewrite) (q : Nat) := inside t.starts op q

theorem makeEq {c : Nat} (h : c < 625) :
    (make c).outgoing.toNat = rank c ∧ (make c).internal.toNat = address c := by
  have upper := low c
  rw [make,readCode h,Option.getD_some,byteValue,UInt8.toNat_ofNat']
  exact ⟨rfl,Nat.mod_eq_of_lt (by omega)⟩

theorem addresses {c : Nat} (h : c < 625) :
    c < codes.size ∧ (make c).outgoing.toNat < exits.size ∧
    (make c).internal.toNat < patterns.size := by
  rw [sizes.1,sizes.2,records,(makeEq h).1,(makeEq h).2]
  exact ⟨h,by rw [← census.1];exact slot c,low c⟩

theorem outputs {c : Nat} (h : c < 625) :
    (make c).ends = Joint.paired (sample c) ∧ (make c).starts = masks (sample c) := by
  obtain ⟨_,a,b⟩ := addresses h
  have endValue : lookupExit c = some (make c).ends := by
    have e := Array.getElem?_eq_getElem a
    simp only [lookupExit,Token.ends,make,readCode h,Option.getD_some] at e ⊢
    simp only [e,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.getD_some]
  have maskValue : fetch (address c) = some (make c).starts := by
    rw [Token.starts,← (makeEq h).2,fetch,Array.getElem?_eq_getElem b];rfl
  exact ⟨Option.some.inj (endValue.symm.trans (original h)),
    (Option.some.inj (maskValue.symm.trans (fetch_eq (low c)))).trans (expand c)⟩

theorem exitValue {xs : Bytes} (len : xs.length = 4) (op : Rewrite) :
    (make (code xs)).transfer op = summary op xs := by
  cases op with
  | ferment => rw [Token.transfer,(outputs (small xs)).1,exitEq len,Joint.right]
  | shift p => rw [Token.transfer,(outputs (small xs)).1,exitEq len,Joint.left xs p]

theorem startValue {xs : Bytes} (len : xs.length = 4) (op : Rewrite)
    {q : Nat} (lo : q < Segment.width op) :
    (make (code xs)).flags op q = flags op q xs := by
  rw [Token.flags,(outputs (small xs)).2,interiorEq len,interior len op lo]

theorem footprint : codes.size + 2*exits.size + 2*patterns.size = 1215 := by
  rw [sizes.1,sizes.2,records]

end Tile

end RCompress.Brotli.Segment
