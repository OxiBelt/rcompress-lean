import RCompress.Formats.Deflate.PriceStatistics

namespace RCompress.Deflate.Describe.Pulse.Nines
open Joint

def tags (xs : List Nat) := xs.map (· == 9)

def block (b : Batch) := List.replicate b.size true ++ [false]

def layout (bs : List Batch) := bs.flatMap block

theorem skip {u : Nat} (diff : u ≠ 9) (xs : List Nat) :
    group (batches (u::xs)) 9 = group (batches xs) 9 := by
  rw [batches]
  simp only [group,List.filter_cons,beq_eq_false_iff_ne.mpr diff,Bool.false_eq_true,↓reduceIte]
  cases xs with
  | nil => rfl
  | cons v vs =>
    by_cases eq : u = v
    · subst v
      rw [span,ite_eq_left rfl,List.drop_succ_cons,batches]
      simp [diff]
    · rw [span,ite_eq_right eq,List.drop_zero]

theorem run (n : Nat) {u : Nat} (diff : u ≠ 9) (ys : List Nat) :
    group (batches (List.replicate (n+1) 9 ++ u :: ys)) 9 =
      ⟨9,n⟩ :: group (batches ys) 9 := by
  have width : span 9 (List.replicate n 9 ++ u::ys) = n := by
    induction n with
    | zero => simp [span,Ne.symm diff]
    | succ n ih => rw [List.replicate_succ,List.cons_append,span,ite_eq_left rfl,ih]
  rw [List.replicate_succ,List.cons_append,batches,width]
  rw [List.drop_append_of_le_length (by simp),List.drop_replicate,Nat.sub_self,List.replicate_zero,List.nil_append]
  change Batch.mk 9 n :: group (batches (u::ys)) 9 = _
  rw [skip diff]

end RCompress.Deflate.Describe.Pulse.Nines

namespace RCompress.Deflate.Describe.Pulse.Nines
open Joint

theorem extract {xs : List Nat} {n : Nat} {rest : List Bool}
    (eq : tags xs = List.replicate n true ++ false :: rest) :
    ∃ u ys, u ≠ 9 ∧ xs = List.replicate n 9 ++ u::ys ∧ tags ys = rest := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => contradiction
    | cons u ys =>
      simp [tags] at eq
      exact ⟨_,_,eq.1,rfl,eq.2⟩
  | succ n ih =>
    cases xs with
    | nil => contradiction
    | cons u ys =>
      rw [List.replicate_succ,List.cons_append] at eq
      obtain ⟨first,tail⟩ := List.cons.inj eq
      obtain ⟨v,z,diff,h,ok⟩ := ih tail
      have same : u = 9 := beq_iff_eq.mp first
      exact ⟨_,_,diff,by rw [List.replicate_succ,List.cons_append,same,h],ok⟩

theorem blank {xs : List Nat} {n : Nat} (eq : tags xs = List.replicate n false) :
    group (batches xs) 9 = [] := by
  induction xs generalizing n with
  | nil => simp [group,batches]
  | cons u ys ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      rw [List.replicate_succ] at eq
      obtain ⟨diff,eq⟩ := List.cons.inj eq
      rw [skip (by simpa using diff),ih eq]

theorem read {xs : List Nat} {n : Nat} {bs : List Batch}
    (eq : tags xs = layout bs ++ List.replicate n false) :
    stats (batches xs) 9 = collect bs := by
  induction bs generalizing xs with
  | nil => rw [stats,blank (n := n) (by simpa [layout] using eq)]
  | cons b bs ih =>
    simp only [layout,List.flatMap_cons,block,List.append_assoc,List.cons_append,
      List.nil_append] at eq
    obtain ⟨u,ys,h,rfl,tail⟩ := extract eq
    have hit := ih (xs := ys) tail
    rw [stats,Batch.size,run _ h,collect,collect]
    unfold stats at hit
    rw [hit]

end RCompress.Deflate.Describe.Pulse.Nines

namespace RCompress.Deflate.Describe.Pulse.Nines

structure Row where
  q : Nat
  r : Nat
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  v : Nat
  deriving Repr, DecidableEq, BEq, Inhabited

namespace Row

def s (x : Row) := x.a+x.b+x.c+x.d+x.e

def goal (x : Row) : Bank :=
  ⟨3*x.q+x.r+x.s,x.a,x.b,x.c,x.d,x.e,x.a+x.b+x.v⟩

def toll (x : Row) := 4*x.q+9*x.a+10*x.b+5*x.c+6*x.d+7*x.e+6*x.v +
  if x.r = 0 then 0 else x.r+1

def Valid (x : Row) := x.r ≤ 2 ∧ 11 ≤ x.s ∧ x.toll ≤ 308

def core (x : Row) :=
  Box.many x.a 7 ++ Box.many x.b 8 ++ Box.many x.c 3 ++ Box.many x.d 4 ++ Box.many x.e 5

def direct (x : Row) := Box.many x.q 2 ++ if x.r = 0 then [] else [Batch.mk 9 (x.r-1)]

def front (x : Row) := x.core.take 10

def pieces (x : Row) := x.front ++ Bank.extend x.v (x.core.drop 10) ++ x.direct

theorem apart {x y : Row} (a : x.r ≤ 2) (b : y.r ≤ 2) (eq : x.goal = y.goal) :
    x = y := by
  cases x;cases y
  simp only [goal,s,Bank.mk.injEq] at eq a b
  congr 1 <;> omega

theorem size (x : Row) : x.core.length = x.s := by
  simp [core,Box.many,s,Nat.add_assoc]

theorem small (x : Row) (b : Batch) (h : b ∈ x.core) : 3 ≤ b.more ∧ b.more ≤ 8 := by
  simp only [core,Box.many,List.mem_append,List.mem_replicate] at h
  rcases h with ((((h|h)|h)|h)|h) <;> rw [h.2] <;> decide

/-- Only the run lengths enter the layout and counters.
    The value field of these batches is ignored. -/
theorem residue (x : Row) :
    collect x.core = ⟨x.s,x.a,x.b,x.c,x.d,x.e,x.a+x.b⟩ := by
  simp [core,Box.append,Box.homogeneous,Bank.add,Box.multiply,entry,s,Nat.add_assoc]

theorem singles {x : Row} (ok : x.r ≤ 2) :
    collect x.direct = {fixed := 3*x.q+x.r} := by
  have choices : x.r = 0 ∨ x.r = 1 ∨ x.r = 2 := by omega
  rcases choices with h|h|h <;>
    simp [direct,h,Box.append,Box.homogeneous,Bank.add,Box.multiply,entry,collect,Nat.mul_comm]

end Row
end RCompress.Deflate.Describe.Pulse.Nines

namespace RCompress.Deflate.Describe.Pulse.Nines.Row

variable {x : Row}

theorem core_count (ok : x.Valid) : x.front.length = 10 ∧ 0 < (x.core.drop 10).length := by
  have := ok.2.1
  rw [front,List.length_take,List.length_drop,size]
  omega

theorem last (ok : x.Valid) :
    collect (Bank.extend x.v (x.core.drop 10)) =
      (collect (x.core.drop 10)).add {full := x.v} := by
  have pos := (core_count ok).2
  cases hit : x.core.drop 10 with
  | nil => rw [hit] at pos;contradiction
  | cons b bs =>
    have h := x.small b (List.mem_of_mem_drop (by rw [hit];simp))
    rw [Bank.extend,collect,collect,Bank.over _ _ (.inr h.1)]
    simp only [Bank.add];congr 1 <;> omega

theorem collected (ok : x.Valid) : collect x.pieces = x.goal := by
  have eq : (collect x.front).add (collect (x.core.drop 10)) =
      ⟨x.s,x.a,x.b,x.c,x.d,x.e,x.a+x.b⟩ := by
    rw [← Box.append,front,List.take_append_drop,residue]
  have assoc (u v z : Bank) : u.add (v.add z) = (u.add v).add z := by
    simp only [Bank.add,Nat.add_assoc]
  rw [pieces,Box.append,Box.append,last ok,assoc,eq,singles ok.1]
  simp [Bank.add,goal,Nat.add_comm]

theorem number (ok : x.Valid) :
    x.pieces.length = x.s + x.q + if x.r = 0 then 0 else 1 := by
  have len (bs : List Batch) : (Bank.extend x.v bs).length = bs.length := by
    cases bs <;> rfl
  have := ok.2.1
  rw [pieces,List.length_append,List.length_append,len,(core_count ok).1,
    List.length_drop,size,direct,List.length_append,Box.many,List.length_replicate]
  split <;> simp only [List.length_cons,List.length_nil] <;> omega

end RCompress.Deflate.Describe.Pulse.Nines.Row

namespace RCompress.Deflate.Describe.Pulse.Nines

theorem measure (bs : List Batch) :
    (layout bs).length = (bs.map Batch.size).sum + bs.length ∧
    (layout bs).count false = bs.length := by
  induction bs with
  | nil => simp [layout]
  | cons b bs ih =>
    have shape := show layout (b::bs) = block b ++ layout bs from rfl
    rw [shape,List.length_append,List.count_append,ih.1,ih.2]
    simp [block,List.count_replicate]
    omega

theorem trimmed {xs : List Batch} (le : ∀ b ∈ xs, b.more ≤ 8) :
    (layout xs).length ≤ xs.length * 10 := by
  induction xs with
  | nil => simp [layout]
  | cons b bs ih =>
    obtain ⟨a,r⟩ := List.forall_mem_cons.mp le
    have := ih r
    change (block b ++ layout bs).length ≤ _
    simp only [block,Batch.size,List.length_append,List.length_replicate,List.length_cons,
      List.length_nil]
    omega

theorem counts (ys : List Bool) : ys.count false + ys.count true = ys.length := by
  induction ys with
  | nil => rfl
  | cons b ys ih => cases b <;> simp <;> omega

namespace Row
variable {x : Row}

theorem exact (ok : x.Valid) : (layout x.pieces).length = x.toll := by
  rw [(measure _).1,← (Bank.built _).2.1,collected ok,number ok,goal,Bank.mass,toll]
  unfold s;dsimp;split <;> omega

theorem first (ok : x.Valid) : (layout x.front).length ≤ 100 ∧
    (layout x.front).count false = 10 := by
  have h := trimmed (xs := x.front) (fun b mem =>
    (small x b (List.mem_of_mem_take mem)).2)
  rw [(core_count ok).1] at h
  exact ⟨h,(measure _).2.trans (core_count ok).1⟩

end Row
end RCompress.Deflate.Describe.Pulse.Nines

namespace RCompress.Deflate.Describe.Pulse.Nines.Row

def pattern (x : Row) := layout x.pieces ++ List.replicate (316-x.toll) false

def left (x : Row) := x.pattern.take 286

def right (x : Row) := x.pattern.drop 286

variable {x : Row}

theorem split (x : Row) : x.left ++ x.right = x.pattern := List.take_append_drop ..

theorem reconstruct {xs : List Nat} (ok : x.Valid) (eq : tags xs = x.pattern) :
    stats (batches xs) 9 = x.goal := (read eq).trans (collected ok)

theorem lengths (ok : x.Valid) :
    x.pattern.length = 316 ∧ x.left.length = 286 ∧ x.right.length = 30 := by
  have := ok.2.2
  rw [left,right,List.length_take,List.length_drop,pattern,
    List.length_append,exact ok,List.length_replicate]
  omega

theorem room (ok : x.Valid) : x.left.count true ≤ 276 ∧ x.right.count true ≤ 22 := by
  have count := counts x.left
  obtain ⟨_,len,_⟩ := lengths ok
  have h : 10 ≤ x.left.count false := by
    obtain ⟨a,b⟩ := first ok
    simp only [left,pattern,pieces,layout,List.flatMap_append,List.append_assoc]
    unfold layout at a b
    rw [List.take_append,List.take_of_length_le (Nat.le_trans a (by decide)),
      List.count_append,b]
    omega
  refine ⟨by omega,?_⟩
  have lim := ok.2.2
  have le := List.count_le_length (a := true) (l := (layout x.pieces).drop 286)
  rw [List.length_drop,exact ok] at le
  rw [right,pattern,List.drop_append,List.count_append,List.drop_replicate,List.count_replicate]
  simpa using Nat.le_trans le (show x.toll-286 ≤ 22 by omega)

end RCompress.Deflate.Describe.Pulse.Nines.Row

namespace RCompress.Deflate.Describe.Pulse.Nines

def seed (q r i k : Nat) : Row :=
  let select := fun j => if j = i then k else 0
  ⟨q,r,select 0,select 1,select 2,select 3,select 4,0⟩

def seeds (i : Nat) : List Row :=
  (List.range 3).flatMap fun r =>
  [11,12,16,19,24,31,37,41,49,55,61].flatMap fun k =>
  [0,1,2,3,5,8,13,21,34,55].flatMap fun q =>
    let x := seed q r i k
    let hi := (308-x.toll)/6
    if x.toll ≤ 308 then [0,hi/2,hi].eraseDups.map (fun v => {x with v := v}) else []

end RCompress.Deflate.Describe.Pulse.Nines
