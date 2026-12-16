import RCompress.Formats.Deflate.Coupled.NibbleLanes

import RCompress.Core.EqualPhase

namespace RCompress.Deflate.Coupled.Nibble
open RCompress.Deflate.Dynamic LZ Wire PrefixCode

theorem byteEq {a : Window} {xs : Bytes} (ok : Within a xs) :
    pack (canonical a xs) = payloadBytes a xs := by
  match xs with
  | [] =>
    rw [payloadBytes]
    change pack (high 4 15) = _
    apply unpack_injective
    rw [unpack_pack]
    decide +kernel
  | [x] =>
    have first := (relative (ok x List.mem_cons_self)).1
    rw [payloadBytes]
    change pack (high 4 (offset a x) ++ (high 4 15 ++ [])) = _
    rw [following (by omega) (by decide),show pack [] = [] from pack_unpack []]
  | x::y::zs =>
    obtain ⟨p,rest⟩ := List.forall_mem_cons.mp ok
    obtain ⟨q,tail⟩ := List.forall_mem_cons.mp rest
    have l := (relative p).1
    have r := (relative q).1
    have eq : canonical a (x::y::zs) =
        high 4 (offset a x) ++ (high 4 (offset a y) ++ canonical a zs) := by
      simp [canonical]
    rw [eq,following (by omega) (by omega),byteEq tail,payloadBytes]
    rfl

def lead (a : Window) := pack ((model a).lead true)
def encode (a : Window) (xs : Bytes) := lead a ++ payloadBytes a xs

theorem leadLen (a : Window) : ((model a).lead true).length = 8*(tier a).bytes := by
  simp only [Learned.Model.lead,List.length_cons]
  have h := leadSize a
  change (fields a).length+1+1+1 = _
  omega

theorem length (a : Window) : (lead a).length = (tier a).bytes := by
  rw [lead,pack_length,leadLen]
  omega

theorem equal {a : Window} {xs : Bytes} (ok : Within a xs) :
    encode a xs = (model a).raw (xs.map Token.lit) := by
  rw [Learned.Model.packed (ready ok),Learned.Model.encode,payload ok,
    FirstPad.full _ _ (by rw [leadLen];omega),byteEq ok]
  rfl

theorem sizeExact (a : Window) (xs : Bytes) :
    (encode a xs).length = (tier a).bytes + xs.length/2 + 1 := by
  rw [encode,List.length_append,length,size,Nat.add_assoc]

end RCompress.Deflate.Coupled.Nibble
