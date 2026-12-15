import RCompress.Formats.Deflate.DPenaltyModel

namespace RCompress.Deflate.Describe.Pulse.JointKey.Bucket.Bill

def cell (k a n : Nat) := k * (n * Weighted.cost a) + credit k a - activeFee n

theorem conservation (k a n : Nat) :
    cell k a n + activeFee n = k * (n * Weighted.cost a) + credit k a :=
  Nat.sub_add_cancel (place ..)

theorem count_cons (a : Nat) (xs : List Nat) :
    reward * Weighted.active (a::xs) = activeFee a + reward * Weighted.active xs := by
  by_cases zero : a = 0 <;> simp [Weighted.active,activeFee,zero,Nat.mul_add,Nat.add_comm]

theorem mass_eq {x : Bank} (ok : x.OK) :
    x.mass = x.singles + x.a*8 + x.b*9 + x.c*4 + x.d*5 + x.e*6 + x.extra*6 := by
  simp only [Bank.OK,Bank.singles,Bank.residues,Bank.extra,Bank.mass] at *;omega

theorem details {x : Bank} (ok : x.OK) (w : Nat) :
    let k := price + slots w
    loss x w = cell k 1 x.singles + cell k 8 x.a + cell k 9 x.b + cell k 4 x.c +
      cell k 5 x.d + cell k 6 x.e + cell k 6 x.extra := by
  let k := price+slots w
  have equal := paid ok w
  have pieces : bill x w = k*x.singles + k*(x.a*8) + k*(x.b*9) + k*(x.c*4) +
      k*(x.d*5) + k*(x.e*6) + k*(x.extra*6) +
      (credit k 1 + credit k 8 + credit k 9 + credit k 4 + credit k 5 +
        credit k 6 + credit k 6) := by
    rw [bill,mass_eq ok]
    simp [grants,k,Bank.prices,Nat.mul_add,Nat.add_assoc]
  have singles := conservation k 1 x.singles
  have a := conservation k 8 x.a
  have b := conservation k 9 x.b
  have c := conservation k 4 x.c
  have d := conservation k 5 x.d
  have e := conservation k 6 x.e
  have extra := conservation k 6 x.extra
  rw [pieces,Bank.coords] at equal
  simp only [count_cons,show Weighted.active [] = 0 by rfl,Nat.mul_zero] at equal
  simp [Weighted.cost] at singles a b c d e extra
  dsimp only [k] at *
  omega

end RCompress.Deflate.Describe.Pulse.JointKey.Bucket.Bill

namespace RCompress.Deflate.Describe.Pulse.JointKey.Bucket.Bill

variable {k n : Nat}

theorem under (lo : 2293 ≤ k) (hi : k ≤ 2296) (a n : Nat) :
    2293*(n*Weighted.cost a) + (18676-2296*Weighted.cost a) ≤ cell k a n + activeFee n := by
  rw [conservation]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ lo)
    (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hi) _)

theorem direct {n : Nat} (lo : 2293 ≤ k) (hi : k ≤ 2296) (ok : cell k 1 n ≤ 2882) :
    n = 1 ∨ (n = 2 ∧ 1961 ≤ cell k 1 n) := by
  have pay := under lo hi 1 n
  simp [Weighted.cost,activeFee,reward] at pay
  split at pay <;> omega

theorem rare {n : Nat} (lo : 2293 ≤ k) (hi : k ≤ 2296) (ok : cell k 9 n ≤ 2882) :
    n = 0 ∨ (n = 1 ∧ 1961 ≤ cell k 9 n) := by
  have pay := under lo hi 9 n
  simp [Weighted.cost,activeFee,reward] at pay
  split at pay <;> omega

theorem common {n a : Nat} (lo : 2293 ≤ k) (hi : k ≤ 2296) (ok : cell k a n ≤ 2882)
    (mid : a = 4 ∨ a = 5 ∨ a = 6) : n = 1 := by
  have pay := under lo hi a n
  rcases mid with rfl|rfl|rfl <;> simp [Weighted.cost,activeFee,reward] at pay <;>
    split at pay <;> omega

theorem residue {x : Bank} {w : Nat} (ok : x.OK) (deep : w = 13 ∨ w = 14 ∨ w = 15)
    (small : loss x w ≤ 2882) :
    x.mass % 8 = 6 ∨ (x.mass % 8 = 7 ∧ 1961 ≤ loss x w) := by
  have range : 2293 ≤ price+slots w ∧ price+slots w ≤ 2296 := by
    rcases deep with rfl|rfl|rfl <;> decide
  have account := details ok w
  dsimp only at account
  have u := direct (n := x.singles) range.1 range.2 (by omega)
  have b := rare (n := x.b) range.1 range.2 (by omega)
  have c := common (n := x.c) (a := 4) range.1 range.2 (by omega) (by decide)
  have d := common (n := x.d) (a := 5) range.1 range.2 (by omega) (by decide)
  have e := common (n := x.e) (a := 6) range.1 range.2 (by omega) (by decide)
  have f := common (n := x.extra) (a := 6) range.1 range.2 (by omega) (by decide)
  rw [mass_eq ok]
  omega

end RCompress.Deflate.Describe.Pulse.JointKey.Bucket.Bill

namespace RCompress.Deflate.Describe.Pulse.JointKey.Bucket.Bill
open PrefixCode

theorem last_three (bs : List Batch) :
    loss (stats bs 13) 13 + loss (stats bs 14) 14 + loss (stats bs 15) 15 ≤
      residual bs values := by
  have eq : values = [1,2,3,4,5,6,7,8,9,10,11,12] ++ [13,14,15] := by decide
  rw [residual,eq,List.map_append,List.sum_append]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

theorem parity (xs : List Nat) (filled : used xs 15 = 65536) :
    2882 < residual (batches xs) values := by
  apply Nat.lt_of_not_ge
  intro small
  have le := Nat.le_trans (last_three _) small
  have one (w : Nat) : (stats (batches xs) w).OK := (Bank.built _).1
  have a := residue (w := 13) (one 13) (by decide) (by omega)
  have b := residue (w := 14) (one 14) (by decide) (by omega)
  have c := residue (w := 15) (one 15) (by decide) (by omega)
  rw [frequency] at a b c
  rw [used,used,used] at filled
  change 2*(2*(2*used xs 12 + xs.count 13)+xs.count 14)+xs.count 15 = 65536 at filled
  omega

end RCompress.Deflate.Describe.Pulse.JointKey.Bucket.Bill

namespace RCompress.Deflate.Describe.Pulse.JointKey.Bucket

theorem feasible {b : Dynamic.Books} (ok : Dynamic.CountsOK b)
    (legal : Dynamic.Legal .complete b.literals b.distances) :
    Weighted.active (vector (batches (Joint.input b))) ≤ 70 := by
  apply Nat.le_of_not_gt
  intro many
  obtain ⟨full,le⟩ := Bill.tight ok legal many
  exact Nat.not_le_of_lt (Bill.parity _ full) le

theorem physical_reads {b : Dynamic.Books} (ok : Dynamic.CountsOK b)
    (legal : Dynamic.Legal .complete b.literals b.distances) :
    (schedule (batches (Joint.input b))).length ≤ 140 := by
  have fits := valid (Joint.total_widths ok)
  rw [schedule,(Weighted.visits fits.2).1]
  have := feasible ok legal
  omega

end RCompress.Deflate.Describe.Pulse.JointKey.Bucket

namespace RCompress.Deflate.Describe.Pulse.JointKey.Bucket.WireCase
open RCompress.Deflate.Dynamic PrefixCode

def stripe (n : Nat) (ws : List Nat) := ws.flatMap (List.replicate n)

def high := [5,6,7,8,9,10,11,12,13,14,15]

def ll := [0,10,0,0] ++ stripe 1 [5,6,9] ++ stripe 7 [7,8,10,11,12,13,14,15] ++
  stripe 4 high ++ stripe 5 high ++ stripe 6 [7,8,9,10,11,12,13,14,15] ++
  stripe 8 [11,12,13,14,15] ++ stripe 9 [12,13,14] ++ [4,4,4]

def dd := [4] ++ List.replicate 7 0 ++ [1] ++ List.replicate 6 0 ++ [2] ++
  List.replicate 5 0 ++ [3] ++ List.replicate 4 0 ++ [4] ++ List.replicate 3 0

def witness : Books := ⟨ll,dd,by decide +kernel,by decide +kernel⟩

theorem valid : CountsOK witness ∧ Legal .complete witness.literals witness.distances := by
  unfold CountsOK;decide +kernel

theorem hits : Weighted.active (vector (batches (Joint.input witness))) = 70 := by
  decide +kernel

end RCompress.Deflate.Describe.Pulse.JointKey.Bucket.WireCase

namespace RCompress.Deflate.Describe.Pulse.JointKey.Bucket.WireCase
open LZ Wire RCompress.Deflate.Dynamic

theorem charged : (schedule (batches (Joint.input witness))).length = 140 := by
  have ok := Bucket.valid (Joint.total_widths valid.1)
  rw [schedule,(Weighted.visits ok.2).1,hits]

theorem threshold (read test : Nat) :
    (∀ b : Books, CountsOK b → Legal .complete b.literals b.distances →
      sparsePrice read test (batches (Joint.input b)) ≤ densePrice read (batches (Joint.input b))) ↔
      122*test ≤ 104*read := by
  constructor
  · intro ok
    have h := ok witness valid.1 valid.2
    have few : number (batches (Joint.input witness)) = 0 := by decide +kernel
    rw [sparsePrice,densePrice,few,charged] at h
    omega
  · intro h b size legal
    have count := Nat.mul_le_mul_right read (physical_reads size legal)
    have extra := Nat.mul_le_mul_left (number (batches (Joint.input b))) (by omega : test ≤ 2*read)
    simp only [sparsePrice,densePrice,Nat.add_mul]
    omega

def payload : List Token := [.lit 1, .copy 1 3]

theorem ready : Ready witness.ll witness.dd payload := by
  refine ⟨valid.2.1,List.forall_mem_cons.mpr ⟨?_,List.forall_mem_cons.mpr ⟨?_,by simp⟩⟩⟩
  · change 0 < PrefixCode.width ll 1;decide +kernel
  · refine ⟨by decide,by decide,by decide,by decide,?_,?_⟩
    · change 0 < PrefixCode.width ll (lengthSymbol 3);decide +kernel
    · change 0 < PrefixCode.width dd (Band.find 1 offsets);decide +kernel

def file (fields : Bits) := Gzip.wrap {} [1,1,1,1] (pack (true :: false :: true ::
  (fields ++ body witness.ll witness.dd payload)))

theorem issued : ∃ bits, write .complete witness menu = some bits ∧
    Gzip.decode 4 (file bits) = some [1,1,1,1] := by
  obtain ⟨bits,hit,head⟩ := write_exists valid.1 valid.2
  have ok : Expands limits [] payload [1,1,1,1] := by
    have step : Step limits [1] (.copy 1 3) [1,1,1] := by
      refine ⟨by decide,rfl,by decide,by decide,?_⟩
      intro i hi
      change i < 3 at hi
      have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases cases with rfl|rfl|rfl <;> rfl
    exact .cons (first := [1]) (rest := [1,1,1]) rfl
      (.cons (first := [1,1,1]) (rest := []) step (.nil _))
  have block : Block .complete 32768 0 [] true [1,1,1,1]
      (true :: false :: true :: (bits ++ body witness.ll witness.dd payload)) :=
    .dynamic head ⟨_,body_encoding.mpr ⟨ready,rfl⟩,ok⟩
  exact ⟨bits,hit,Gzip.decode_iff.mpr ⟨by decide,
    (Gzip.wrap_spec Gzip.default_valid (StreamBits.last block).pack).file⟩⟩

end RCompress.Deflate.Describe.Pulse.JointKey.Bucket.WireCase

namespace RCompress.Deflate.Describe.Pulse.JointKey.Bucket.Explore

def t := Bill.reward
def p := Bill.price

def penalties (w : Nat) := [1,8,9,4,5,6,6].map (fun a => t - a*(p+2^(15-w)))

def minimum := [0,1,5,10,16,22,30,39]

def subsidy (w : Nat) := (penalties w).sum

def possible (w : Nat) :=
  (minimum.zipIdx.flatMap fun (a,k) =>
    (List.range (if k == 0 then 1 else 10)).map fun i =>
      (a+i,k,subsidy w+(a+i)*(p+2^(15-w))-t*k)).mergeSort (fun a b => a.2.2 ≤ b.2.2)

abbrev Path := List (Nat × Nat)

def seek (plans : Array (List (Nat × Nat × Nat))) : Nat → Nat → Nat → Nat → Nat → List Path
  | 0,bits,_,count,_ => if bits == 0 && count == 0 then [[]] else []
  | w+1,bits,n,count,left =>
      ((plans[w+1]?.getD []).takeWhile (·.2.2 ≤ left)).flatMap fun (m,k,cost) =>
        if bits < m || n < m || count < k || (bits-m)%2 != 0 then [] else
        (seek plans w ((bits-m)/2) (n-m) (count-k) (left-cost)).map (fun tail => tail++[(m,k)])

def pool (target n z : Nat) : List Path :=
  let charge := z*(z+1)/2
  let reserve := Bill.zeroGrant + p*charge-t*z + (318-n)*p + target*t
  if 1328878 < reserve then [] else
    seek ((List.range 16).map possible).toArray 15 65536 (n-charge) (target-z) (1328878-reserve)

def matchesBook (row : Path) (b : Dynamic.Books) :=
  let bs := batches (Joint.input b)
  row == values.map (fun w => ((stats bs w).mass,Weighted.active (stats bs w).coords))

end RCompress.Deflate.Describe.Pulse.JointKey.Bucket.Explore
