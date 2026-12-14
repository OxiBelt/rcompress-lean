import RCompress.Algorithms.KnownTags

namespace RCompress.Deflate.Screen.Residual.Known
open LZ

def samples := (List.range 6).flatMap fun k =>
  [List.replicate k (Token.copy 1 3),
   List.replicate (k-1) (.copy 1 3) ++ [.lit 0],
   List.replicate k (.lit 0),
   List.replicate (k-1) (.lit 0) ++ [.lit 255],
   List.replicate (k-2) (.lit 0) ++ [.lit 255,.lit 255]]

def signature (i : Nat) := Wire.value (samples.map (decode i).read)

def find (n : Nat) := ((List.range 22).map signature).idxOf n

theorem injective : (List.range 22).all fun i => find (signature i) == i := by decide +kernel

variable {s t : Meter} {p : Nat}

theorem separated (a : Form s) (b : Form t) (x : ¬strong s) (y : ¬strong t) :
    Same p s t ↔ (stop s p).rank = (stop t p).rank := by
  obtain ⟨left,first⟩ := ranked a x p
  obtain ⟨right,last⟩ := ranked b y p
  constructor
  · intro agree
    have eq : signature (stop s p).rank = signature (stop t p).rank := by
      rw [signature,signature,first,last]
      exact congrArg Wire.value (List.map_congr_left fun ts _ => by
        rw [answer a x,answer b y,agree])
    have i := eq_of_beq (List.all_eq_true.mp injective _ (List.mem_range.mpr left))
    have j := eq_of_beq (List.all_eq_true.mp injective _ (List.mem_range.mpr right))
    exact i.symm.trans ((congrArg find eq).trans j)
  · intro eq ts
    rw [eq,last] at first
    rw [← answer a x,← answer b y,first]

end RCompress.Deflate.Screen.Residual.Known
