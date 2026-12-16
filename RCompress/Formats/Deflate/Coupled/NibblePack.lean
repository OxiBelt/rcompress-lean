import RCompress.Formats.Deflate.Coupled.NibbleWord

namespace RCompress.Deflate.Coupled.Nibble
open RCompress.Deflate.Dynamic LZ Wire PrefixCode

def mirror (x : Nat) :=
  8*(x%2)+4*(x/2%2)+2*(x/4%2)+x/8%2

def fuse (x y : Nat) := UInt8.ofNat (mirror x + 16*mirror y)
def first (u : UInt8) := mirror (u.toNat%16)
def second (u : UInt8) := mirror (u.toNat/16)

theorem range (x : Nat) : mirror x < 16 := by unfold mirror;omega

theorem inverse {x : Nat} (lo : x < 16) : mirror (mirror x) = x := by
  have h : ∀ i : Fin 16, mirror (mirror i.val) = i.val := by decide +kernel
  exact h ⟨x,lo⟩

theorem split {x y : Nat} (hx : x < 16) (hy : y < 16) :
    first (fuse x y) = x ∧ second (fuse x y) = y := by
  have a := range x
  have b := range y
  rw [first,second,fuse,UInt8.toNat_ofNat',Nat.mod_eq_of_lt (show mirror x+16*mirror y < 2^8 by omega),
    show (mirror x+16*mirror y)%16 = mirror x by omega,
    show (mirror x+16*mirror y)/16 = mirror y by omega,inverse hx,inverse hy]
  trivial

theorem join (u : UInt8) : fuse (first u) (second u) = u := by
  have lim := u.toNat_lt
  rw [fuse,first,second,inverse (by omega),inverse (by omega),
    show u.toNat%16+16*(u.toNat/16) = u.toNat by omega,UInt8.ofNat_toNat]

theorem octet_eq {x y : Nat} (hx : x < 16) (hy : y < 16) :
    octet (fuse x y) = high 4 x ++ high 4 y := by
  have go : ∀ i j : Fin 16,
      octet (fuse i.val j.val) = high 4 i.val ++ high 4 j.val := by decide +kernel
  exact go ⟨x,hx⟩ ⟨y,hy⟩

theorem following {x y : Nat} (hx : x < 16) (hy : y < 16) (tail : Bits) :
    pack (high 4 x ++ (high 4 y ++ tail)) = fuse x y :: pack tail := by
  rw [← List.append_assoc,← octet_eq hx hy]
  exact pack_append [fuse x y] tail

end RCompress.Deflate.Coupled.Nibble
