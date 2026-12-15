import RCompress.Algorithms.Waves.TokenJump
import RCompress.Algorithms.Waves.TransferEquivalence
import RCompress.Formats.Deflate.WirePath

namespace RCompress.LZ.Wave.Direct.Shape

def pad (n : Nat) := (List.replicate n (0 : UInt8)).map Token.lit

def sample (i n d k : Nat) := pad i ++ .copy d n :: pad k

variable {w cap n d e i k : Nat} {p : Limits}

theorem zeros (pos : 0 < d) (room : d ≤ cap) (n : Nat) :
    Copy (List.replicate cap 0) d (List.replicate n 0) := by
  rw [Copy,List.length_replicate]
  refine ⟨pos,room,?_⟩
  intro j lt
  rw [List.length_replicate] at lt
  rw [List.getElem?_replicate_of_lt lt,List.replicate_append_replicate,
    List.getElem?_replicate_of_lt (by omega)]

theorem validSample (legal : Range p d n) (pos : 0 < d) (room : d ≤ cap)
    (i k : Nat) :
    Expands p (List.replicate cap 0) (sample i n d k) (List.replicate (i+(n+k)) 0) := by
  rw [sample,expands_append,← List.replicate_append_replicate,
    ← List.replicate_append_replicate (n := n)]
  refine ⟨_,_,literals _ _ _,?_,rfl⟩
  rw [List.replicate_append_replicate]
  exact Expands.cons ⟨legal,List.length_replicate,zeros pos (by omega) n⟩ (literals ..)

theorem pad_ops (cap n : Nat) : Shortcut.program cap (pad n) = testWord n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pad,List.replicate_succ,List.map_cons,← pad,Shortcut.program,List.flatMap_cons,
      ← Shortcut.program,ih,testWord,testWord,List.replicate_succ]
    rfl

theorem enter (live : 0 < i) (fit : i ≤ w) :
    scan w (start w) (testWord i) = ⟨1,i⟩ := by
  have wide := Nat.lt_of_lt_of_le live fit
  rw [testWord,constant _ (show 0 < capacity w (.byte 0) from wide),capacity,jump]
  simp only [start,Nat.sub_self,Nat.sub_zero,ite_eq_right (by omega : ¬i ≤ 0),charge,
    Nat.div_eq_of_lt (show i-1 < w by omega),Nat.mod_eq_of_lt (show i-1 < w by omega),
    Nat.sub_add_cancel live]

end RCompress.LZ.Wave.Direct.Shape

namespace RCompress.LZ.Wave.Direct.Shape

variable {w cap n d e i k : Nat} {p : Limits}

theorem paid (pos : 0 < d) (live : 0 < i) (fit : i ≤ w) (cap n : Nat) :
    Period.transfer w cap d n ⟨1,i⟩ = bump (act w cap n d i) := by
  have wide := Nat.lt_of_lt_of_le live fit
  rw [act,Period.transfer_eq _ _ wide pos (show 0 < (Carry.mk 1 i).used from live),
    Period.transfer_eq _ _ wide pos (show 0 < (Carry.mk 0 i).used from live)]
  exact raised w ⟨0,i⟩ _

theorem sampleCost (pos : 0 < d) (live : 0 < i) (fit : i ≤ w) (cap n k : Nat) :
    count w (Shortcut.program cap (sample i n d k)) =
      (scan w (act w cap n d i) (testWord k)).issued+1 := by
  have wide := Nat.lt_of_lt_of_le live fit
  have eq : Shortcut.program cap (sample i n d k) =
      testWord i ++ (Shortcut.copy cap d n ++ testWord k) := by
    rw [sample,Shortcut.program,List.flatMap_append,List.flatMap_cons,← Shortcut.program,
      ← Shortcut.program,pad_ops,pad_ops];rfl
  rw [count,eq,Direct.append,enter live fit,Direct.append,
    ← Period.transfer_eq _ _ wide pos (show 0 < (Carry.mk 1 i).used from live),
    paid pos live fit,raised]
  rfl

theorem obstruction (wide : 0 < w) (legal : Range p d n) (other : Range p e n)
    (one : 0 < d) (two : 0 < e) (dl : d ≤ cap) (el : e ≤ cap)
    (miss : check w cap n d e = false) :
    ∃ i k, 0 < i ∧ i ≤ w ∧ k ≤ w ∧
      Expands p (List.replicate cap 0) (sample i n d k) (List.replicate (i+(n+k)) 0) ∧
      Expands p (List.replicate cap 0) (sample i n e k) (List.replicate (i+(n+k)) 0) ∧
      Period.cost w cap (sample i n e k) < Period.cost w cap (sample i n d k) := by
  have no : ¬ NoLoss w cap n d e := by
    intro all
    have yes := (exact wide legal.2.1 one two).mpr ((literal wide one).mp all)
    rw [miss] at yes;contradiction
  unfold NoLoss at no
  simp only [Classical.not_forall,Nat.not_le] at no
  obtain ⟨i,l,h,k,le,better⟩ := no
  have left := validSample legal one dl i k
  have right := validSample other two el i k
  exact ⟨i,k,l,h,le,left,right,by
    rw [Period.result right wide,Period.result left wide,sampleCost two l h,sampleCost one l h]
    exact Nat.succ_lt_succ better⟩

end RCompress.LZ.Wave.Direct.Shape
