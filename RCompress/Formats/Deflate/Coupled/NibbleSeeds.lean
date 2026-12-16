import RCompress.Formats.Deflate.Coupled.NibbleAffine

namespace RCompress.Deflate.Coupled.Nibble
open RCompress.Deflate.Dynamic LZ Wire PrefixCode

namespace Packed

def exceptions := [0,1,2,101,102,139,140,239,240,241]

def bytes (n w : Nat) := (List.range n).map (fun i => UInt8.ofNat (w/256^i))

def image : Array UInt8 :=
  let pre := [5,0,133,13,0,0,5,32,135,5,0,0,8,5,32,135,9,0,0,4,
    5,0,183,13,0,0,5,64,5,9,0,0,8]
  let rows := lines.flatMap (fun l => [l.start,l.stop,l.low,l.high].map UInt8.ofNat ++ bytes 6 l.seed)
  let singles := exceptions.flatMap (fun i => UInt8.ofNat i :: bytes 5 (exceptional i))
  (pre++rows++singles).toArray

def cell (i : Nat) := image[i]?.getD 0
def loadLE (i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (cell i).toNat+256*loadLE (i+1) n

def location : Tier → Nat × Nat
  | .dense => (0,6)
  | .single => (6,7)
  | .double => (13,7)
  | .short => (20,6)
  | .far => (26,7)

def front (t : Tier) :=
  let (i,n) := location t
  (List.range n).map (fun k => cell (i+k))

def fetch (id : Fin 7) : Line :=
  let i := 33+10*id.val
  ⟨(cell i).toNat,(cell (i+1)).toNat,loadLE (i+4) 6,(cell (i+2)).toNat,(cell (i+3)).toNat⟩

def pointId (i : Nat) :=
  if i < 3 then i else if i < 103 then i-98 else if i < 141 then i-134 else i-232

def point (i : Nat) := loadLE (103+6*pointId i+1) 5

def valueAt (a : Window) :=
  match which a.val with
  | some j => (fetch j).atIndex a.val
  | none => point a.val

theorem budget : image.size = 163 := by decide +kernel

theorem banks (t : Tier) : front t = t.bank := by
  apply unpack_injective
  rw [Tier.bank,unpack_pack,align_already (by rw [List.length_take,Tier.shared];omega)]
  cases t <;> decide +kernel

theorem rows : ∀ j : Fin 7, fetch j = line j ∧ 33+10*j.val+10 ≤ 103 := by decide +kernel

theorem singles : ∀ i : Window, which i.val = none →
    (point i.val = exceptional i.val ∧ (cell (103+6*pointId i.val)).toNat = i.val ∧
      103+6*pointId i.val+6 ≤ image.size) := by
  decide +kernel

theorem matchValue (a : Window) : valueAt a = suffixWord a.val := by
  unfold valueAt suffixWord
  cases h : which a.val with
  | some j => simp [(rows j).1]
  | none => exact (singles a h).1

def build (a : Window) :=
  let t := tier a
  front t ++ little (t.bytes-(location t).2) (valueAt a)

theorem bounds (t : Tier) :
    (location t).1+(location t).2 ≤ 33 ∧ t.bytes-(location t).2 = t.row := by
  cases t <;> decide +kernel

theorem build_eq (a : Window) : build a = lead a := by
  rw [← correct,synth]
  simp only [build,(bounds _).2,matchValue,banks]

end Packed

end RCompress.Deflate.Coupled.Nibble
