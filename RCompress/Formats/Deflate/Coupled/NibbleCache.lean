import RCompress.Formats.Deflate.Coupled.NibbleBlock

import RCompress.Core.BitPrefix

namespace RCompress.Deflate.Coupled.Nibble
open RCompress.Deflate.Dynamic LZ Wire PrefixCode

def Tier.metaBits (t : Tier) := true::false::true::t.meta.bits
def Tier.shared (t : Tier) := t.metaBits.length/8
def Tier.bank (t : Tier) := pack (t.metaBits.take (8*t.shared))
def tail (a : Window) := (lead a).drop (tier a).shared

theorem Tier.count (t : Tier) : t.bank.length = t.shared := by
  rw [bank,pack_length,List.length_take,shared]
  omega

theorem shares (a : Window) : (lead a).take (tier a).shared = (tier a).bank := by
  have eq : (model a).lead true = (tier a).metaBits ++
      Script.write (tier a).meta (commands a) := rfl
  apply unpack_injective
  rw [unpackTake,lead,unpack_pack,align_already (by rw [leadLen];omega),
    eq,List.take_append_of_le_length (by unfold Tier.shared;omega),Tier.bank,unpack_pack,
    align_already (by rw [List.length_take,Tier.shared];omega)]

theorem project (a : Window) : (tier a).bank ++ tail a = lead a := by
  rw [← shares,tail,List.take_append_drop]

def Tier.row (t : Tier) := t.bytes-t.shared

theorem tailLength (a : Window) : (tail a).length = (tier a).row := by
  rw [tail,List.length_drop,length,Tier.row]

theorem Tier.sizes (t : Tier) : 6 ≤ t.shared ∧ t.shared ≤ 7 ∧
    5 ≤ t.row ∧ t.row ≤ 6 ∧ t.shared+t.row = t.bytes := by
  cases t <;> decide +kernel

def palette := [Tier.dense,.single,.double,.short,.far]
def fullBytes := ((List.finRange 242).map (fun a => (tier a).bytes)).sum
def projectedBytes := (palette.map Tier.shared).sum +
  ((List.finRange 242).map (fun a => (tier a).row)).sum

theorem footprint : fullBytes = 3030 ∧ projectedBytes = 1439 := by decide +kernel

end RCompress.Deflate.Coupled.Nibble
