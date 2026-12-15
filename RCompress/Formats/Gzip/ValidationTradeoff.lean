import RCompress.Formats.Gzip.ValidationLandings

namespace RCompress.Gzip.Subfields.Check.Fan
open Wire.Observation

/-- A subfield taking exactly 256 bytes. -/
def block : Subfield := ⟨0,1,List.replicate 252 7⟩

def chain : Nat → List Subfield
  | 0 => []
  | n+1 => block :: chain n

theorem length (n : Nat) : (chain n).length = n := by
  induction n <;> simp_all [chain]

theorem size (n : Nat) : (bytes (chain n)).length = 256*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [chain,bytes_cons,List.length_append,Subfields.size,ih]
    simp only [block,List.length_replicate]
    omega

theorem join (m n : Nat) :
    bytes (chain m) ++ bytes (chain n) = bytes (chain (m+n)) := by
  induction m with
  | zero => rw [Nat.zero_add];rfl
  | succ m ih =>
    rw [Nat.succ_add,chain,chain,bytes_cons,List.append_assoc,ih,bytes_cons]

def payload (l h : UInt8) := List.replicate l.toNat (7 : UInt8) ++ bytes (chain h.toNat)
def layout (l h : UInt8) :=
  Subfield.mk 0 1 (payload l h) :: chain (255-h.toNat)

theorem payload_size (l h : UInt8) : (payload l h).length = amount l h := by
  simp [payload,size,amount]

theorem mass (l h : UInt8) : (layout l h).length = 256-h.toNat := by
  have := h.toNat_lt
  simp only [layout,List.length_cons,length]
  omega

theorem suffix (l h : UInt8) :
    payload l h ++ bytes (chain (255-h.toNat)) = payload l 255 := by
  have := h.toNat_lt
  rw [payload,payload,List.append_assoc,join,Nat.add_sub_of_le (by omega : h.toNat ≤ 255)]
  rfl

theorem wire (l h : UInt8) :
    bytes (layout l h) = 0::1::l::h::payload l 255 := by
  have le : [l,h] = Wire.little 2 (amount l h) := (Wire.leField_iff.mp (half l h)).2
  rw [layout,bytes_cons,Subfield.bytes]
  simp only [payload_size,← le,List.cons_append,List.nil_append,suffix]

theorem extent (l h : UInt8) : (bytes (layout l h)).length = 65284+l.toNat := by
  rw [wire]
  simp only [List.length_cons,payload_size,amount,show (255:UInt8).toNat = 255 from rfl]
  omega

theorem well {l : UInt8} (ok : l.toNat ≤ 251) (h : UInt8) : Subfields.valid (layout l h) := by
  have := h.toNat_lt
  refine ⟨?_,by rw [extent];omega⟩
  rw [legal,layout,List.forall_mem_cons]
  constructor
  · exact ⟨by change (1:UInt8) ≠ 0;decide,by simp only [payload_size,amount];omega⟩
  · generalize 255-h.toNat = n
    induction n with
    | zero => simp [chain]
    | succ n ih =>
      rw [chain,List.forall_mem_cons]
      exact ⟨⟨by decide,by change (List.replicate 252 (7 : UInt8)).length < 65536;rw [List.length_replicate];decide⟩,ih⟩

end RCompress.Gzip.Subfields.Check.Fan

namespace RCompress.Gzip.Subfields.Check.Fan

def seen (s : List Nat) (i n : Nat) := ∀ k, k < n →
  i+256*k+1 ∈ s ∧ i+256*k+2 ∈ s ∧ i+256*k+3 ∈ s

theorem spelling (n : Nat) : bytes (chain (n+1)) =
    0::1::252::0::(List.replicate 252 7 ++ bytes (chain n)) := by
  rw [chain,bytes_cons,Subfield.bytes]
  change (0 :: 1 :: Wire.little 2 (List.replicate 252 (7 : UInt8)).length ++ _) ++ _ = _
  rw [List.length_replicate,show Wire.little 2 252 = [252,0] from by decide +kernel,List.append_assoc]
  rfl

theorem forcing {s : List Nat} {i n : Nat} (ok : seen s i n) :
    Forces s i (bytes (chain n)) := by
  induction n generalizing i with
  | zero =>
    intro cs len _
    have eq := List.eq_nil_of_length_eq_zero (show cs.length = 0 from len)
    rw [eq]
    exact Check.empty
  | succ n ih =>
    rw [spelling]
    obtain ⟨a,b,c⟩ := ok 0 (by omega)
    simp only [Nat.mul_zero,Nat.add_zero] at a b c
    apply enough a (by decide)
    intro low high allowed
    obtain rfl := allowed.1 b
    obtain rfl := allowed.2 c
    rw [show amount 252 0 = 252 from rfl]
    refine ⟨by rw [List.length_append,List.length_replicate];omega,?_⟩
    rw [List.drop_left' List.length_replicate]
    apply ih
    intro k lt
    have h := ok (k+1) (by omega)
    rwa [show i+4+252+256*k = i+256*(k+1) by omega]

def sites (l : UInt8) :=
  [1,2] ++ (List.range 255).flatMap (fun k =>
    let i := nextAt 0 l k
    [i+1,i+2,i+3])

theorem sites_count (l : UInt8) : (sites l).length = 767 := by
  simp only [sites,List.length_append,List.length_cons,List.length_nil,List.length_flatMap,
    List.map_const',List.sum_replicate_nat,List.length_range]

theorem first (l : UInt8) : 3 ∉ sites l := by
  simp only [sites,List.mem_append,List.mem_flatMap,List.mem_range]
  rintro (bad|⟨k,_,eq⟩)
  · simp at bad
  · simp [nextAt] at eq
    omega

end RCompress.Gzip.Subfields.Check.Fan

namespace RCompress.Gzip.Subfields.Check.Fan
open Wire.Observation

theorem tail (l h : UInt8) :
    seen (sites l) (0+4+amount l h) (255-h.toNat) := by
  intro k lt
  have le : h.toNat+k < 255 := by omega
  have shift : 0+4+amount l h+256*k = nextAt 0 l (h.toNat+k) := by
    unfold nextAt amount;omega
  rw [shift]
  refine ⟨List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨_,List.mem_range.mpr le,?_⟩)),
    List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨_,List.mem_range.mpr le,?_⟩)),
    List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨_,List.mem_range.mpr le,?_⟩))⟩ <;> simp

theorem proof (l h : UInt8) : Forces (sites l) 0 (bytes (layout l h)) := by
  rw [wire]
  apply enough (List.mem_append.mpr (.inl (by simp))) (by decide)
  intro a b ok
  obtain rfl := ok.1 (List.mem_append.mpr (.inl (by simp)))
  rw [← suffix l b,List.drop_left' (payload_size l b)]
  exact ⟨by rw [List.length_append,payload_size];omega,forcing (tail l b)⟩

theorem stable (l h : UInt8) :
    Agree (sites l) (bytes (layout l 0)) (bytes (layout l h)) := by
  rw [wire,wire]
  intro i hit
  have ne : i ≠ 3 := fun eq => first l (eq ▸ hit)
  rcases i with _|_|_|_|i <;> first | rfl | contradiction

def plan (l : UInt8) := guided (bytes (layout l 0)).toArray
  (baseline (bytes (layout l 0)).length) (sites l)

theorem valid (l : UInt8) : (plan l).Correct (bytes (layout l 0)).length :=
  targeted (self (proof l 0)) ((origin (self (proof l 0))).mp (proof l 0))

theorem trace (l h : UInt8) : (plan l).run (bytes (layout l h)) = (true,sites l) :=
  follows _ (stable l h)

end RCompress.Gzip.Subfields.Check.Fan

namespace RCompress.Gzip.Subfields.Check.Fan

def Preserves (p : Reader) (xs : List Subfield) (r : Nat) :=
  ∀ ys, Subfields.valid ys → (bytes ys).length = (bytes xs).length →
    p.run (bytes ys) = p.run (bytes xs) → (p.run (bytes ys)).2.length ≤ 3*ys.length + r

def Achievable (n r : Nat) :=
  ∃ p : Reader, p.Correct n ∧ ∃ xs, Subfields.valid xs ∧ (bytes xs).length = n ∧
    (p.run (bytes xs)).2.length < 3*xs.length ∧ Preserves p xs r

theorem lower {n r : Nat} (good : Achievable n r) : 764 ≤ r := by
  obtain ⟨p,ok,xs,v,rfl,faster,safe⟩ := good
  obtain ⟨ys,fit,len,eq,worse⟩ := tradeoff Landing.improved v ok faster
  have := safe ys fit len eq
  omega

theorem upper (l : UInt8) (small : l.toNat ≤ 251) {r : Nat} (limit : 764 ≤ r) :
    Achievable (65284+l.toNat) r := by
  have correct := valid l
  rw [extent] at correct
  refine ⟨plan l,correct,layout l 0,well small _,extent ..,?_,?_⟩
  · rw [trace,mass]
    simp only [sites_count];decide
  · intro ys _ size same
    rw [same,trace]
    simp only [sites_count]
    have pos : 0 < ys.length := by
      cases ys with
      | nil => rw [extent] at size;change 0 = _ at size;omega
      | cons => simp
    omega

theorem exact {n r : Nat} (lo : 65284 ≤ n) (hi : n < 65536) :
    Achievable n r ↔ 764 ≤ r := by
  refine ⟨lower,fun allowed => ?_⟩
  let l := UInt8.ofNat (n-65284)
  have eq : l.toNat = n-65284 := by
    rw [show l = UInt8.ofNat (n-65284) from rfl,UInt8.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
  have same : 65284+l.toNat = n := by omega
  rw [← same]
  exact upper l (by omega) allowed

theorem endpoint (l : UInt8) :
    (plan l).run (bytes (layout l 255)) = (plan l).run (bytes (layout l 0)) ∧
    ((plan l).run (bytes (layout l 255))).2.length = 3*(layout l 255).length+764 := by
  rw [trace,trace,mass]
  simp only [sites_count]
  decide

end RCompress.Gzip.Subfields.Check.Fan
