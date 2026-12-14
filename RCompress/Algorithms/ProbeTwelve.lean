import RCompress.Cost.AnyLiteral
import RCompress.Formats.Deflate.TrainedFrames

namespace RCompress.Deflate.Screen
open Wire LZ RCompress.Deflate.Dynamic

def test (pos : Nat) (ts : List Token) : Bool :=
  (ts.length ≤ 9 && ts.any isLit) ||
  credit ts ≤ 80+(pos+fixedBits ts+7)%8

/-- Inspect no more than twelve token values and one further
    list cell, independent of the rest of the payload. -/
def probe (pos : Nat) (ts : List Token) : Bool :=
  (ts.drop 12).isEmpty && test pos ts

theorem floor (ts : List Token) : 7*ts.length ≤ credit ts := by
  have cheap : 7*ts.length ≤ total false ts := by
    induction ts with
    | nil => simp
    | cons t ts ih =>
      have low : 7 ≤ fee false t := by
        cases t with
        | lit x =>
          have := x.toNat_lt
          simp only [fee,symbolWidth]
          repeat' first | omega | split
        | copy => simp [fee]
      simp only [total,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢;omega
  exact Nat.le_trans cheap (Nat.le_max_left ..)

theorem bounded (pos : Nat) (ts : List Token) : probe pos ts = test pos ts := by
  have large := floor ts
  by_cases lt : ts.length ≤ 12
  · simp [probe,List.drop_eq_nil_of_le lt]
  have not : test pos ts = false := by
    have no : ¬credit ts ≤ 80+(pos+fixedBits ts+7)%8 := by omega
    simp [test,show ¬ts.length ≤ 9 by omega,no]
  simp [probe,not]

theorem bits (ts : List Token) :
    fixedBits ts = 3+(body fixedLL fixedD ts).length := by
  rw [fixedBits,fixed_body_length _ 1];omega

variable {b : Books} {ts : List Token} {pos : Nat} {hdr code : Bits} {h xs : Bytes}

theorem passed (yes : probe pos ts) (ok : HeaderSpec .complete b hdr)
    (run : BodySpec b.ll b.dd ts code) :
    (pos+fixedBits ts+7)/8 ≤ (pos+3+hdr.length+code.length+7)/8 := by
  simp only [bounded,test,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at yes
  rw [bits] at *
  rcases yes with ⟨few,lit⟩|low
  · have := single ok run few lit;omega
  · have := bytes ok run pos low;omega

theorem skips (yes : probe 0 ts) (valid : Expands limits h ts xs) :
    Packed.bytesFor ts ≤ (Training.raw ts).length := by
  have code : BodySpec (Training.train ts).ll (Training.train ts).dd ts
      (body (Training.train ts).ll (Training.train ts).dd ts) :=
    body_encoding.mpr ⟨Training.trained valid,rfl⟩
  have le := passed yes (Training.header_ok ts) code
  have f : (Packed.block 64 ts).length = Packed.bytesFor ts := Packed.size 64 (fixed_ready valid)
  rw [← f,Packed.equal 64 (fixed_ready valid),
    serialized_size,Training.raw_size valid]
  omega

def pick (xs : Bytes) (ts : List Token) :=
  if probe 0 ts then Training.fallback xs ts else Training.pick xs ts

theorem identical (valid : Expands limits h ts xs) :
    pick xs ts = Training.pick xs ts := by
  rw [pick]
  split
  next e =>
    have := skips e valid
    rw [Training.pick,ite_eq_right (by omega)]
  next => rfl

def compress (p : Training.Source) (h xs : Bytes) := pick xs (p.tokens h xs)

theorem equal (p : Training.Source) (h xs : Bytes) :
    compress p h xs = Training.compress p h xs := identical (p.valid ..)

end RCompress.Deflate.Screen
