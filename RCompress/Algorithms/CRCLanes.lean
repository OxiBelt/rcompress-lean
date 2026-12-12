import RCompress.Checksum.CRC

/-!
Slicing by four. Each of the four lookup addresses depends only on
one input byte and a different octet of the original running state.
-/
namespace RCompress.CRC

theorem byte_shift (b : UInt8) : byte b >>> 8 = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  have eq : byte b = b.toBitVec.setWidth 32 := by
    rw [byte,← UInt8.toNat_toBitVec,BitVec.ofNat_toNat]
  rw [eq,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_setWidth,
    BitVec.getLsbD_of_ge b.toBitVec _ (by omega)]
  simp

theorem drain (s : Word) : s >>> 32 = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  rw [BitVec.getLsbD_ushiftRight,BitVec.getLsbD_of_ge s _ (by omega)]
  simp

theorem unroll (s : Word) (b : UInt8) (xs : Bytes) :
    run s (b :: xs) =
    ticks (8*(xs.length+1)) (lowWord 8 (s ^^^ byte b)) ^^^ run (s >>> 8) xs := by
  change run (step s b) xs = _
  rw [step,separate,shift_xor,byte_shift,BitVec.xor_zero,BitVec.xor_comm _ (ticks ..),
    delta,Nat.mul_succ,ticks_add]

def laneTable (n : Nat) :=
  ((List.range 256).map fun i => ticks (8*n) (BitVec.ofNat 32 i)).toArray

def tab1 := laneTable 1
def tab2 := laneTable 2
def tab3 := laneTable 3
def tab4 := laneTable 4

def probe (tab : Array Word) (s : Word) (b : UInt8) :=
  tab[(s ^^^ byte b).toNat % 256]?.getD 0

theorem probe_eq (n : Nat) (s : Word) (b : UInt8) :
    probe (laneTable n) s b = ticks (8*n) (lowWord 8 (s ^^^ byte b)) := by
  simp only [probe,laneTable,List.getElem?_toArray,List.getElem?_map,
    List.getElem?_range (Nat.mod_lt _ (by decide : 0 < 256)),Option.map_some,Option.getD_some]
  rfl

def four (s : Word) (a b c d : UInt8) :=
  let x := probe tab4 s a
  let y := probe tab3 (s >>> 8) b
  let z := probe tab2 (s >>> 16) c
  let u := probe tab1 (s >>> 24) d
  (x ^^^ y) ^^^ (z ^^^ u)

theorem four_eq (s : Word) (a b c d : UInt8) : four s a b c d = run s [a,b,c,d] := by
  rw [unroll,unroll,unroll,unroll,shift_add,shift_add,shift_add]
  simp only [four,tab1,tab2,tab3,tab4,probe_eq,BitVec.xor_assoc,List.length_cons,
    List.length_nil,show 8+8 = 16 by rfl,show 16+8 = 24 by rfl,show 24+8 = 32 by rfl,drain]
  have done : run 0#32 [] = 0#32 := rfl
  rw [done,BitVec.xor_zero]

def sliced (s : Word) : Bytes → Word
  | a :: b :: c :: d :: xs => sliced (four s a b c d) xs
  | rest => rest.foldl update s

theorem sliced_eq (s : Word) (xs : Bytes) : sliced s xs = run s xs := by
  induction s, xs using sliced.induct with
  | case1 s a b c d xs ih =>
    rw [sliced,ih,four_eq,← append]
    rfl
  | case2 => rw [sliced.eq_2,update_eq]; all_goals first | rfl | assumption

def digest4 (xs : Bytes) := (sliced init xs ^^^ init).toNat

theorem digest4_eq (xs : Bytes) : digest4 xs = digest xs := by
  rw [digest4,sliced_eq]
  rfl

theorem bound (xs : Bytes) : digest xs < 2^32 :=
  (run init xs ^^^ init).isLt

end RCompress.CRC
