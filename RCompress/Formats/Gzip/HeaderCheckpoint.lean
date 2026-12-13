import RCompress.Formats.Gzip.HeaderNumber
import RCompress.Formats.ZlibOpen

namespace RCompress.Gzip.Skip.Compact
open Wire

abbrev BaseState := Scanner.Shelf 4 ⊕ Fin 6 × Info
abbrev ExtraState := Info × Scanner.Shelf 2 ⊕ Fin 65535 × Info
abbrev State := (BaseState ⊕ ((ExtraState ⊕ Info) ⊕ Info)) ⊕ Info × Scanner.Shelf 2
abbrev Code := BitVec 57

def encode (s : State) : Code := BitVec.ofNat 57 (numbered.rank s)
def decode (word : Code) : Option State :=
  if word.toNat < numbered.count then some (numbered.unrank word.toNat) else none

theorem rank_eq (s : State) : (encode s).toNat = numbered.rank s := by
  rw [encode,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (numbered.bound s) width.2)]

theorem decode_eq (s : State) : decode (encode s) = some s := by
  rw [decode,rank_eq,ite_eq_left (numbered.bound _),numbered.decode]

theorem minimal (f : State → BitVec 56) (inj : ∀ x y, f x = f y → x = y) : False := by
  have eq : ∀ x y, (f x).toNat = (f y).toNat → x = y :=
    fun x y same => inj _ _ (BitVec.eq_of_toNat_eq same)
  obtain ⟨x,high⟩ := required numbered width.1 (fun s => (f s).toNat) eq
  exact Nat.not_lt_of_ge high (f x).isLt

def save : Gate State Unit → Gate Code Unit
  | .need s => .need (encode s)
  | .accept x => .accept x
  | .reject => .reject

def restore : Gate Code Unit → Gate State Unit
  | .need w => match decode w with
    | some s => .need s
    | none => .reject
  | .accept x => .accept x
  | .reject => .reject

theorem restored (g : Gate State Unit) : restore (save g) = g := by
  cases g <;> simp [save,restore,decode_eq]

def start := save scanner.start

def feed (s : Gate Code Unit) (xs : Bytes) : Gate Code Unit × Bytes :=
  let (next,r) := scanner.feed (restore s) xs
  (save next,r)

theorem continuation (s : Gate Code Unit) (xs ys : Bytes) :
    feed s (xs++ys) = let (next,r) := feed s xs; feed next (r++ys) := by
  rw [feed,Scanner.resume]
  simp only [feed,restored]

theorem finished (xs : Bytes) : Scanner.finish (feed start xs) =
    (readHeader xs).map (fun v => ((),v.2)) := by
  rw [feed,start,restored,← same,← equivalent,Scanner.read,Scanner.fromState]
  cases scanner.feed scanner.start xs with
  | mk state tail => cases state <;> rfl

end RCompress.Gzip.Skip.Compact

namespace RCompress.Zlib.Opening
open Wire

def flagsCode : Numbering Bool :=
  ((Numbering.numbers 1 (by decide)).optional).transform Option.isSome
    (fun b => if b then some 0 else none)
    (by intro b;cases b <;> rfl)
    (by rintro (_|x);rfl;have : x = 0 := Fin.ext (by have := x.isLt;change x.val = 0;omega);subst x;rfl)

def settingsCode : Numbering Settings :=
  ((Numbering.numbers 8 (by decide)).pair flagsCode).transform (fun p => ⟨p.1,p.2⟩)
    (fun s => (s.exponent,s.preset)) (fun _ => rfl) (fun _ => rfl)

def nested :=
  (Scanner.numbered 1).choice (settingsCode.pair (Scanner.numbered 3))

theorem bits : 2^28 < nested.count ∧ nested.count ≤ 2^29 := by decide +kernel

theorem packed {d : Option Bytes} (xs : Bytes) :
    Scanner.finish ((scanner d).packed nested (Scanner.freeze nested (scanner d).start) xs) =
      (scanner d).read xs := by
  rw [Scanner.packed_eq,Scanner.read,Scanner.fromState]
  cases (scanner d).feed (scanner d).start xs with
  | mk state tail => cases state <;> rfl

end RCompress.Zlib.Opening
