import RCompress.Formats.Zstd.Reverse.MergeTransfer
import RCompress.Cost.ZstdSizing

namespace RCompress.Zstd.Backward.Fuse
open RCompress.Zstd.Quotient RCompress.Zstd.Seq FSE

def Ready (xs : List Sequence) := ∀ q ∈ xs, Defaultable q

theorem state {xs : List Sequence} (ok : Ready xs) : (tally xs).state.Valid := by
  obtain ⟨_,valid,eq⟩ := state_of ok
  rw [eq];exact class_valid valid

theorem triangle (a b c : Class) : gap a c ≤ gap a b + gap b c := by
  have le (i j k : Nat) : penalty i k ≤ penalty i j + penalty j k := by
    unfold penalty
    repeat' first | omega | split
  unfold gap
  have x := le a.ll b.ll c.ll
  have y := le a.ml b.ml c.ml
  omega

def credit (xs ys : List Sequence) :=
  (tally xs).bits + gap (tally xs).state (tally ys).state + 9*(ys.length-xs.length)

structure Reduces (xs ys : List Sequence) : Prop where
  left : Ready xs
  right : Ready ys
  nil : xs = [] ↔ ys = []
  length : xs.length ≤ ys.length
  bound : credit xs ys ≤ (tally ys).bits

variable {xs ys zs : List Sequence}

theorem Reduces.same (ok : Ready xs) : Reduces xs xs :=
  ⟨ok,ok,Iff.rfl,Nat.le_refl _,by simp [credit,gap,penalty]⟩

theorem Reduces.trans (a : Reduces xs ys) (b : Reduces ys zs) : Reduces xs zs := by
  refine ⟨a.left,b.right,a.nil.trans b.nil,Nat.le_trans a.length b.length,?_⟩
  have k := triangle (tally xs).state (tally ys).state (tally zs).state
  have low := a.bound
  have high := b.bound
  have l := a.length
  have h := b.length
  unfold credit at low high ⊢
  omega

theorem head (q : Sequence) (xs : List Sequence) :
    tally (q::xs) =
      ⟨advance (tally xs).state q,pay (tally xs).state xs.isEmpty q + (tally xs).bits,
        (tally xs).count+1⟩ := by
  change prepend q (tally xs) = _
  simp [prepend,advance,pay,count_eq]

theorem combine {l v x y : Nat} (a : Defaultable ⟨l,v,x⟩) (b : 3 ≤ y)
    (limit : x+y ≤ 131074) (rest : Ready xs) :
    Reduces (⟨l,v,x+y⟩::xs) (⟨l,v,x⟩::⟨0,1,y⟩::xs) := by
  have term : xs.isEmpty → (tally xs).state.ll = 0 := by
    intro empty
    have := List.isEmpty_iff.mp empty
    subst xs;rfl
  have ⟨lit,small,_⟩ := a.1
  simp only at lit small
  have good : Defaultable ⟨l,v,x+y⟩ := ⟨⟨lit,by dsimp;omega,limit⟩,a.2⟩
  have second : Defaultable ⟨0,1,y⟩ :=
    ⟨⟨Nat.zero_le _,b,by dsimp;omega⟩,by dsimp;decide,by dsimp;decide⟩
  refine ⟨List.forall_mem_cons.mpr ⟨good,rest⟩,
    List.forall_mem_cons.mpr ⟨a,List.forall_mem_cons.mpr ⟨second,rest⟩⟩,
    by simp,by simp,?_⟩
  have le := transfer (state rest) term lit small b limit v
  simp only [credit,head,List.isEmpty_cons,List.length_cons]
  dsimp only at le
  omega

end RCompress.Zstd.Backward.Fuse
