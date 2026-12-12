import RCompress.Algorithms.ContextCertificate

namespace RCompress.Brotli.Context

/-- The high bits supplied by the left operand are constant across a
    row, so only the low bits can merge older-byte classes. -/
theorem mask_eq (p : Nat) {a b n : Nat} (ha : a < 2^n) (hb : b < 2^n) :
    p ||| a = p ||| b ↔ (p % 2^n) ||| a = (p % 2^n) ||| b := by
  constructor
  · intro eq
    have projected := congrArg (fun x => x % 2^n) eq
    simpa [Nat.or_mod_two_pow,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using projected
  · intro e
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or,Nat.testBit_or]
    by_cases lt : i < n
    · have proj := congrArg (fun x : Nat => x.testBit i) e
      simpa [Nat.testBit_or,Nat.testBit_mod_two_pow,lt] using proj
    · have le := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt lt)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha le),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb le)]

def lowBits (t : Tables) (x : UInt8) := (t.low[x.toNat]?.getD 0).toNat % 4

def project (mask : Nat) (k : Key) : Signature := (0,mask ||| k.1,k.2)

theorem key_bounds (t : Tables) (x : UInt8) : (key t x).1 < 4 ∧ (key t x).2 < 8 := by
  have le : x.toNat < 256 := x.toNat_lt
  have a : x.toNat < t.high.size := by rw [t.sizes.2.1]; exact le
  have b : x.toNat < t.signed.size := by rw [t.sizes.2.2]; exact le
  simp only [key,Array.getElem?_eq_getElem a,Array.getElem?_eq_getElem b,Option.getD_some]
  have one : t.high[x.toNat] < 4 := of_decide_eq_true (Array.all_eq_true.mp t.bounds.2.1 _ a)
  have two : t.signed[x.toNat] < 8 := of_decide_eq_true (Array.all_eq_true.mp t.bounds.2.2 _ b)
  exact ⟨one,two⟩

theorem signature_eq (t : Tables) (x a b : UInt8) :
    signature t (x,a) = signature t (x,b) ↔
      project (lowBits t x) (key t a) = project (lowBits t x) (key t b) := by
  have ha := key_bounds t a
  have hb := key_bounds t b
  have one := mask_eq (t.low[x.toNat]?.getD 0).toNat (n := 2) ha.1 hb.1
  have two := mask_eq ((t.signed[x.toNat]?.getD 0).toNat * 8) (n := 3) ha.2 hb.2
  rw [show 2^3 = 8 by rfl,Nat.mul_mod_left,Nat.zero_or,Nat.zero_or] at two
  simp only [signature,observe,contextID,project,lowBits,Prod.mk.injEq,true_and]
  exact and_congr one two

theorem distinct_map_size {α : Type} (xs : List α) (f g : α → Signature)
    (same : ∀ a b, f a = f b ↔ g a = g b) :
    (distinct (xs.map f)).length = (distinct (xs.map g)).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have eq : f x ∈ xs.map f ↔ g x ∈ xs.map g := by simp only [List.mem_map,same]
    simp only [List.map_cons, distinct, eq]
    split <;> simp only [List.length_cons,ih]

def classes : List Key :=
  [(0,0),(0,1),(0,2),(1,2),(2,2),(1,3),(2,3),(3,3),(0,3),(0,4),(0,5),(2,5),(2,6),(2,7)]

theorem sample_keys : examples.map (key contextTables) = classes := by decide +kernel

def sizeFor (m : Nat) := if m = 0 then 14 else if m = 3 then 8 else if m = 1 then 11 else 10

theorem mask_sizes {m : Nat} (lt : m < 4) :
    (distinct (classes.map (project m))).length = sizeFor m := by
  have e : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases e with rfl | rfl | rfl | rfl <;> decide +kernel

theorem sample_length (x : UInt8) :
    (samples contextTables x).length = sizeFor (lowBits contextTables x) := by
  rw [samples,distinct_map_size examples _ ((project (lowBits contextTables x)) ∘ key contextTables)
    (signature_eq contextTables x),← List.map_map,sample_keys]
  exact mask_sizes (Nat.mod_lt _ (by decide))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem census :
    (states contextTables).length = 3168 := by
  rw [reduced_census]
  have eq : octets.map (fun x => (samples contextTables x).length) =
      Data.Lut0.toList.map (fun v => sizeFor (v.toNat%4)) := by
    apply List.ext_getElem
    · simp [octets];rfl
    · intro i hi _
      have lt : i < 256 := by simpa [octets] using hi
      have bound : i < Data.Lut0.size := lt
      simp only [List.getElem_map,sample_length,lowBits,octets,List.getElem_range,
        UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show i < 2^8 from lt)]
      change sizeFor ((Data.Lut0[i]?.getD 0).toNat % 4) = _
      rw [Array.getElem?_eq_getElem bound]
      rfl
  rw [eq]
  decide +kernel

theorem needs_twelve (encode : History → Nat) (decode : Nat → Nat → Nat) (k : Nat)
    (fits : ∀ h, encode h < 2^k)
    (exact : ∀ h m, decode (encode h) m = observe contextTables h m) : 12 ≤ k := by
  have lower := minimum encode decode _ fits exact
  rw [census] at lower
  by_cases lt : k < 12
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 11 by omega)
    omega
  · omega

theorem twelve_suffice (h : History) (xs : Bytes) (mode : Nat) :
    let state := xs.foldl (advance contextTables) (pack contextTables h)
    state < 2^12 ∧ current contextTables state mode = observe contextTables (xs.foldl push h) mode := by
  have small : (keys contextTables).length ≤ 16 := by rw [key_count];decide
  rw [packed_future small]
  exact ⟨(pack_parts small _).1,packed_observe small _ mode⟩

/-- Cache the code of the older byte. An update needs just one
    classification lookup and never traverses the full key set. -/
def classLut := (octets.map fun x => classes.idxOf (key contextTables x)).toArray

def shift (state : Nat) (x : UInt8) := 16*x.toNat + classLut[state/16]?.getD 0

def context (state mode : Nat) :=
  fromKey contextTables (unpackNew state) (classes.toArray[state%16]?.getD (0,0)) mode

theorem shift_eq (state : Nat) (valid : state < 4096) (x : UInt8) :
    shift state x = advance contextTables state x := by
  have lt : state/16 < 256 := by omega
  simp only [shift,classLut,List.getElem?_toArray,List.getElem?_map,octets,
    List.getElem?_range lt,Option.map_some,Option.getD_some]
  rw [advance,pack,representative_keys,sample_keys]
  rfl

theorem context_eq (state mode : Nat) : context state mode = current contextTables state mode := by
  rw [context,current,representative_keys,sample_keys,List.getElem?_toArray]

theorem cached_future (h : History) (xs : Bytes) :
    xs.foldl shift (pack contextTables h) = pack contextTables (xs.foldl push h) := by
  have small : (keys contextTables).length ≤ 16 := by rw [key_count];decide
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,List.foldl_cons,shift_eq _ (pack_parts small h).1,advance,
      (pack_parts small h).2.1]
    exact ih _

end RCompress.Brotli.Context
