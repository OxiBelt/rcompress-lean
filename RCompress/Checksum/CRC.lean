import RCompress.Spec.LZ

/-! Reflected CRC-32 with the gzip polynomial. Bit positions are
    numbered from the low end. The bit recurrence is the reference. -/
namespace RCompress.CRC

abbrev Word := BitVec 32
def poly : Word := 0xedb88320
def init : Word := 0xffffffff
def byte (x : UInt8) : Word := BitVec.ofNat 32 x.toNat

def tick (x : Word) := (x >>> 1) ^^^ (if x.getLsbD 0 then poly else 0#32)

def ticks : Nat → Word → Word
  | 0, x => x
  | n+1, x => ticks n (tick x)

def step (s : Word) (x : UInt8) := ticks 8 (s ^^^ byte x)
def run (s : Word) (xs : Bytes) := xs.foldl step s
def digest (xs : Bytes) := (run init xs ^^^ init).toNat

theorem append (s : Word) (xs ys : Bytes) : run s (xs ++ ys) = run (run s xs) ys :=
  List.foldl_append

theorem shift_xor (x y : Word) (n : Nat) :
    (x ^^^ y) >>> n = (x >>> n) ^^^ (y >>> n) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp

theorem shift_add (x : Word) (n m : Nat) : (x >>> n) >>> m = x >>> (n+m) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp [Nat.add_assoc]

theorem tick_xor (x y : Word) : tick (x ^^^ y) = tick x ^^^ tick y := by
  simp only [tick,shift_xor,BitVec.getLsbD_xor]
  cases x.getLsbD 0 <;> cases y.getLsbD 0 <;>
    apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;> simp <;> grind

theorem ticks_xor (n : Nat) (x y : Word) :
    ticks n (x ^^^ y) = ticks n x ^^^ ticks n y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih => rw [ticks,tick_xor,ih,ticks,ticks]

theorem ticks_add (m n : Nat) (x : Word) : ticks (m+n) x = ticks m (ticks n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ,ticks,ih]; rfl

theorem ticks_low_zero (n : Nat) (x : Word) (ok : ∀ i < n, x.getLsbD i = false) :
    ticks n x = x >>> n := by
  induction n generalizing x with
  | zero => simp [ticks]
  | succ n ih =>
    have low := ok 0 (Nat.zero_lt_succ _)
    have shifted : ∀ i < n, (x >>> 1).getLsbD i = false := by
      intro i h
      rw [BitVec.getLsbD_ushiftRight]
      exact ok _ (by omega)
    simp only [ticks,tick,low,Bool.false_eq_true,↓reduceIte,BitVec.xor_zero,ih _ shifted,
      shift_add,Nat.add_comm 1 n]

def lowWord (k : Nat) (x : Word) := BitVec.ofNat 32 (x.toNat % 2^k)

theorem low_bit (x : Word) (k i : Nat) :
    (lowWord k x).getLsbD i = (decide (i < k) && x.getLsbD i) := by
  rw [lowWord,BitVec.getLsbD_ofNat,Nat.testBit_mod_two_pow]
  by_cases h : i < 32
  · simp only [h,decide_true,Bool.true_and]
    rfl
  · simp [h,BitVec.getLsbD_of_ge x _ (Nat.le_of_not_lt h)]

theorem separate (x : Word) (k : Nat) :
    ticks k x = (x >>> k) ^^^ ticks k (lowWord k x) := by
  have clean : ∀ i < k, (x ^^^ lowWord k x).getLsbD i = false := by
    intro i h
    simp [low_bit,h]
  have clear : lowWord k x >>> k = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp [low_bit]; omega
  have e := ticks_low_zero k _ clean
  rw [ticks_xor,shift_xor,clear,BitVec.xor_zero] at e
  rw [← e,BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero]

def table (k : Nat) := ((List.range (2^k)).map fun i => ticks k (BitVec.ofNat 32 i)).toArray

def viaTable (k : Nat) (entries : Array Word) (x : Word) :=
  (x >>> k) ^^^ entries[x.toNat % (2^k)]?.getD 0

theorem table_size (k : Nat) : (table k).size = 2^k := by simp [table]

theorem table_eq (k : Nat) (x : Word) : viaTable k (table k) x = ticks k x := by
  rw [separate x k]
  simp only [viaTable,table,List.getElem?_toArray,List.getElem?_map,
    List.getElem?_range (Nat.mod_lt _ (Nat.two_pow_pos _)),Option.map_some,Option.getD_some]
  rfl

def byteTable := table 8

def update (s : Word) (x : UInt8) := viaTable 8 byteTable (s ^^^ byte x)

theorem update_eq : update = step := by
  funext s x
  exact table_eq ..

def checksum (xs : Bytes) := (xs.foldl update init ^^^ init).toNat

theorem checksum_eq : checksum = digest := by
  funext xs
  rw [checksum,update_eq]
  rfl

/-- Fold a delta in the incoming state through a message independently
    of the message contents. -/
theorem delta (s t : Word) (xs : Bytes) :
    run (s ^^^ t) xs = ticks (8*xs.length) s ^^^ run t xs := by
  induction xs generalizing s t with
  | nil => rfl
  | cons x xs ih =>
    have law : step (s ^^^ t) x = ticks 8 s ^^^ step t x := by
      rw [step,BitVec.xor_assoc,ticks_xor]
      rfl
    change run (step (s ^^^ t) x) xs = _ ^^^ run (step t x) xs
    rw [law,ih,List.length_cons,Nat.mul_succ,ticks_add]

theorem combine (s : Word) (xs ys : Bytes) :
    run s (xs ++ ys) = ticks (8*ys.length) (run s xs) ^^^ run 0#32 ys := by
  simpa only [BitVec.xor_zero,append] using delta (run s xs) 0#32 ys

end RCompress.CRC
