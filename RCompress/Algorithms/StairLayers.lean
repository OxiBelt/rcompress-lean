import RCompress.Algorithms.StairDecode
import RCompress.Cost.LayerSupport
import RCompress.Core.Numbering

namespace RCompress.Marginal

def Layers.coords (s : Layers) := [s.g1,s.g2,s.g4,s.g7,s.g8,s.g9]
def Layers.number (s : Layers) := Stair.rank s.coords

def fromRow : List Nat → Layers
  | [a,b,c,d,e,f] => ⟨a,b,c,d,e,f⟩
  | _ => top 0

def recover (cap n : Nat) := fromRow (Stair.decode cap 6 n)

def capacity (cap : Nat) := Stair.volume cap 6

variable {cap i : Nat} {s : Layers}

theorem bounds (ok : s.Legal cap) : Stair.Ordered cap s.coords := by
  obtain ⟨a,b,c,d,e,f⟩ := ok
  exact ⟨a,b,c,d,e,f,trivial⟩

theorem limit (ok : s.Legal cap) : s.number < capacity cap :=
  Stair.range (bounds ok)

theorem roundtrip (ok : s.Legal cap) : recover cap s.number = s := by
  have eq := Stair.roundtrip (bounds ok)
  change Stair.decode cap 6 s.number = s.coords at eq
  rw [recover,eq];rfl

theorem anyRow {xs : List Nat} (len : xs.length = 6) :
    (fromRow xs).coords = xs := by
  match xs with
  | [_,_,_,_,_,_] => rfl
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | _::_::_::_::_::_::_::_ =>
    simp at len

theorem allValues (small : i < capacity cap) :
    (recover cap i).Legal cap ∧ (recover cap i).number = i := by
  obtain ⟨ok,len,value⟩ := Stair.inverse (d := 6) small
  have e : (recover cap i).coords = Stair.decode cap 6 i := anyRow len
  rw [← e] at ok
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ True at ok
  exact ⟨⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2.1,ok.2.2.2.2.2.1⟩,
    by rw [Layers.number,e,value]⟩

theorem holds (cap : Nat) (xs : List Nat) :
    (pack cap xs).number < capacity cap ∧
    recover cap (pack cap xs).number = pack cap xs :=
  by rw [pack_eq];exact ⟨limit (ordered ..),roundtrip (ordered ..)⟩

theorem query {xs : List Nat} (a : Domain xs) {k cap : Nat} (le : k ≤ cap) :
    (recover cap (pack cap xs).number).query k = optimum xs k :=
  by rw [(holds ..).2,pack_eq,price a le]

end RCompress.Marginal
