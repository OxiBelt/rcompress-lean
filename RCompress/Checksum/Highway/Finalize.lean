import RCompress.Checksum.Highway.Lanes

namespace RCompress.Highway

def rotateParts (k : Nat) (v : Word) : Word :=
  (v.extractLsb' 32 32).rotateLeft k ++ (v.extractLsb' 0 32).rotateLeft k

def lengthMix (s : State) (k : Nat) :=
  let z := BitVec.ofNat 32 k
  {s with x := s.x.map (fun v => v + (z ++ z)),y := s.y.map (rotateParts k)}

/-- The low three bytes beginning at position 16 when the remainder
    has no complete 16-byte half. -/
def smallTail (xs : Bytes) : Bytes :=
  if xs = [] then [] else
  [xs.headD 0,xs[xs.length/2]?.getD 0,xs.getLast?.getD 0]

def pad (xs : Bytes) : Bytes :=
  let n := xs.length
  let k := n - n%4
  let whole := xs.take k
  if n < 16 then
    let last := smallTail (xs.drop k)
    whole ++ List.replicate (16-k) 0 ++ last ++ List.replicate (16-last.length) 0
  else
    whole ++ List.replicate (28-k) 0 ++ xs.drop (n-4)

theorem small_bound (xs : Bytes) : (smallTail xs).length ≤ 3 := by
  rw [smallTail];split <;> simp

theorem padded {xs : Bytes} (short : xs.length < 32) : (pad xs).length = 32 := by
  have := small_bound (xs.drop (xs.length - xs.length%4))
  simp only [pad]
  split <;> simp only [List.length_append,List.length_take,List.length_replicate,
    List.length_drop] <;> omega

def partialPacket (s : State) (xs : Bytes) :=
  if xs = [] then s else update (lengthMix s xs.length) (packet (pad xs))

def Pair.value (p : Pair) : BitVec 128 := p.high ++ p.low
def Pair.trimmed (p : Pair) : BitVec 128 := (p.high.setWidth 62).setWidth 64 ++ p.low

/-- Over binary polynomial coefficients, fold the low 126 bits of
    the upper half by X^128 = X^2 + X. -/
def folded (l h : Pair) := l.value ^^^ (h.trimmed <<< 1) ^^^ (h.trimmed <<< 2)

def reduce (l h : Pair) : Pair :=
  let bits := folded l h
  ⟨bits.extractLsb' 0 64,bits.extractLsb' 64 64⟩

theorem reduce_value (l h : Pair) : (reduce l h).value = folded l h := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [reduce,Pair.value,BitVec.getLsbD_append,BitVec.getLsbD_extractLsb']
  split
  next lt => simp [lt]
  next ge => simp [show i-64 < 64 by omega,show 64+(i-64) = i by omega]

theorem trimmed_bit (p : Pair) (i : Nat) :
    p.trimmed.getLsbD i = (decide (i < 126) && p.value.getLsbD i) := by
  simp only [Pair.trimmed,Pair.value,BitVec.getLsbD_append,BitVec.getLsbD_setWidth]
  by_cases small : i < 64
  · simp [small,show i < 126 by omega]
  by_cases fit : i < 126
  · simp [small,fit,show i-64 < 62 by omega,show i-64 < 64 by omega]
  · simp [small,fit,show ¬i-64 < 62 by omega]

theorem coefficient (l h : Pair) (i : Nat) (inside : i < 128) :
    (reduce l h).value.getLsbD i =
      ((l.value.getLsbD i ^^ (decide (1 ≤ i ∧ i ≤ 126) && h.value.getLsbD (i-1))) ^^
        (decide (2 ≤ i) && h.value.getLsbD (i-2))) := by
  rw [reduce_value,folded]
  simp only [BitVec.getLsbD_xor,BitVec.getLsbD_shiftLeft,inside,decide_true,Bool.true_and,
    trimmed_bit]
  have b (j : Nat) : (!decide (i < j) && decide (i-j < 126)) = decide (j ≤ i ∧ i < 126+j) := by
    rw [Bool.eq_iff_iff];simp;omega
  rw [← Bool.and_assoc,← Bool.and_assoc,b,b]
  simp [inside,Nat.lt_succ_iff]

def finish (s : State) : Lanes :=
  let f := mix 10 s
  let low := f.x+f.u
  let high := f.y+f.v
  join (reduce low.left high.left) (reduce low.right high.right)

def finalize (s : State) (tail : Bytes) := bytes (finish (partialPacket s tail))

theorem output_size (s : State) (tail : Bytes) : (finalize s tail).length = 32 :=
  bytes_size _

end RCompress.Highway
