import RCompress.Formats.Deflate.Coupled.NibbleScan

namespace RCompress.Deflate.Coupled.Nibble
open RCompress.Deflate.Dynamic LZ Wire PrefixCode

variable {a : Window} {xs bs : Bytes} {k : Nat}

theorem Spells.read (h : Spells a xs bs) (lim : xs.length ≤ k)
    (out : Array UInt8) (rest : Bytes) :
    scanInto a k out (bs++rest) = some (out++xs.toArray,rest) := by
  induction h generalizing k out with
  | @stop q sl =>
    rw [List.singleton_append,scanInto,(split (by decide) sl).1,ite_eq_left rfl]
    simp
  | @last x hit =>
    have l := (relative hit).1
    have sep := split (x := offset a x) (y := 15) (by omega) (by decide)
    simp only [List.length_singleton] at lim
    rw [List.singleton_append,scanInto,sep.1,ite_eq_right (by omega),sep.2,
      ite_eq_left rfl,ite_eq_right (by omega),shift hit]
    congr 2
  | @next x y xs bs hit yes _ ih =>
    obtain ⟨l,r,eq⟩ := reverseLane hit yes
    have fst := congrArg Prod.fst eq
    have snd := congrArg Prod.snd eq
    simp only [recover] at fst snd
    simp only [List.length_cons] at lim
    rw [List.cons_append,scanInto,ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),fst,snd,ih (by omega)]
    congr 2
    apply Array.toList_inj.mp
    simp

theorem successful (h : Spells a xs bs) (lim : xs.length ≤ k) (rest : Bytes) :
    scan a k (bs++rest) = some (xs,rest) := by
  rw [scan,h.read lim]
  simp

end RCompress.Deflate.Coupled.Nibble
