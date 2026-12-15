import RCompress.Formats.Gzip.GPhaseModel

namespace RCompress.Steps

/-- Difference array with a zero starting level. -/
abbrev Table := Array Int

def atIndex (a : Table) (i : Nat) := a[i]?.getD 0

def sumTo (a : Table) : Nat → Int
  | 0 => 0
  | n+1 => sumTo a n + atIndex a n

def value (a : Table) (i : Nat) := sumTo a (i+1)

def bump (a : Table) (i : Nat) (k : Int) := a.modify i (·+k)

@[simp] theorem size (a : Table) (i : Nat) (k : Int) :
    (bump a i k).size = a.size := Array.size_modify

theorem update {a : Table} {n : Nat} (room : n ≤ a.size) (i : Nat) (k : Int) :
    sumTo (bump a i k) n = sumTo a n + if i < n then k else 0 := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
    rw [sumTo,sumTo,ih (by omega)]
    unfold atIndex bump
    rw [Array.getElem?_modify,Array.getElem?_eq_getElem room]
    by_cases eq : i = n
    · subst i;simp;omega
    · simp [eq];split <;> split <;> omega

theorem effect {a : Table} {p : Nat} (inRange : p < a.size) (i : Nat) (k : Int) :
    value (bump a i k) p = value a p + if i ≤ p then k else 0 :=
  by simpa only [value,Nat.lt_succ_iff] using update inRange i k

def collect (a : Table) : Nat → Nat → Int → List Int
  | 0,_,_ => []
  | n+1,i,s =>
    let next := s + atIndex a i
    next :: collect a n (i+1) next

def prices (a : Table) := collect a a.size 0 0

theorem expand (a : Table) (n i : Nat) :
    collect a n i (sumTo a i) = (List.range' i n).map (value a) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [collect,List.range'_succ,List.map_cons]
    exact congrArg (List.cons (value a i)) (ih (i+1))

theorem vector (a : Table) : prices a = (List.range a.size).map (value a) := by
  rw [prices,List.range_eq_range'];exact expand a a.size 0

theorem zero (n p : Nat) : value (Array.replicate n 0) p = 0 := by
  suffices ∀ i, sumTo (Array.replicate n 0) i = 0 from this _
  intro i
  induction i with
  | zero => rfl
  | succ i ih => rw [sumTo,ih,atIndex,Array.getElem?_replicate];split <;> rfl

end RCompress.Steps

namespace RCompress.Wire.Observation.Phase
open Steps

/-- First phase where the quotient for address x increases. -/
def edge (w x : Nat) := w - x%w

def span (w p x y : Nat) : Int :=
  1+(lineAt w p y : Int)-(lineAt w p x : Int)

def record (w : Nat) (a : Table) (x y : Nat) :=
  bump (bump (bump a 0 (span w 0 x y)) (edge w y) 1) (edge w x) (-1)

@[simp] theorem size (a : Table) (w x y : Nat) : (record w a x y).size = a.size := by
  simp [record]

variable {w p x y : Nat} {a : Table}

theorem rollover (inside : p < w) (x : Nat) :
    lineAt w p x = lineAt w 0 x + if edge w x ≤ p then 1 else 0 := by
  have pos : 0 < w := by omega
  have rem := Nat.mod_lt x pos
  have eq : p+x = (p+x%w)+w*(x/w) := by rw [Nat.add_assoc,Nat.mod_add_div]
  rw [lineAt,lineAt,Nat.zero_add,eq,Nat.add_mul_div_left _ _ pos,edge]
  split
  next past =>
    have : (p+x%w)/w = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    omega
  next before =>
    rw [Nat.div_eq_of_lt (by omega : p+x%w < w),Nat.zero_add,Nat.add_zero]

theorem contribution (cap : a.size = w) (inside : p < w) (x y : Nat) :
    Steps.value (record w a x y) p = Steps.value a p + span w p x y := by
  have valid : p < a.size := by omega
  have lo : p < (bump a 0 (span w 0 x y)).size := by simpa
  have hi : p < (bump (bump a 0 (span w 0 x y)) (edge w y) 1).size := by simpa
  rw [record,effect hi,effect lo,effect valid,ite_eq_left (Nat.zero_le _)]
  unfold span
  rw [rollover inside x,rollover inside y]
  split <;> split <;> omega

theorem neighboring (pos : 0 < w) (p : Nat) (before : x ≤ y) (same : y ≤ x+w) :
    span w p x y = 1 + (change w x y p : Int) := by
  have eq := capped pos before p
  rw [Nat.min_eq_left same] at eq
  unfold span;omega

theorem distant (pos : 0 < w) (p : Nat) (apart : x+w < y) :
    change w x y p = 1 := by
  have low := rises w p (x+w) y (by omega)
  rw [show lineAt w p (x+w) = lineAt w p x + 1 by
    rw [lineAt,lineAt,← Nat.add_assoc,Nat.add_div_right _ pos]] at low
  rw [change,ite_eq_left (by omega)]

end RCompress.Wire.Observation.Phase

namespace RCompress.Wire.Observation.Phase
open Steps

structure Cluster where
  data : Table
  pending : Option (Nat × Nat)
  groups : Nat

def empty (w : Nat) : Cluster := ⟨Array.replicate w 0,none,0⟩

def push (w : Nat) (q : Cluster) (i : Nat) : Cluster :=
  match q.pending with
  | none => { q with pending := some (i,i), groups := q.groups+1 }
  | some (a,b) =>
    if i ≤ b+w then {q with pending := some (a,i)}
    else ⟨record w q.data a b,some (i,i),q.groups+1⟩

def finish (w : Nat) (q : Cluster) :=
  match q.pending with
  | none => q.data
  | some (a,b) => record w q.data a b

def build (w : Nat) (xs : List Nat) :=
  finish w (xs.foldl (push w) (empty w))

variable {xs : List Nat} {w p a b : Nat} {data : Table}

theorem same_size (w : Nat) (q : Cluster) (xs : List Nat) :
    (finish w (xs.foldl (push w) q)).size = q.data.size := by
  induction xs generalizing q with
  | nil => rw [List.foldl_nil,finish];split <;> simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih,push]
    split
    · rfl
    · split <;> simp

theorem exact_cluster (inside : p < w) (order : (b::xs).Pairwise (· ≤ ·))
    (size : data.size = w) (a count : Nat) :
    Steps.value (finish w (xs.foldl (push w) ⟨data,some (a,b),count⟩)) p =
      Steps.value data p + span w p a b + (crossing w b xs p : Int) := by
  induction xs generalizing b a data count with
  | nil => rw [List.foldl_nil];simp [finish,contribution size inside,crossing]
  | cons x xs ih =>
    obtain ⟨lo,more⟩ := List.pairwise_cons.mp order
    have before := lo x (List.mem_cons_self ..)
    have pos : 0 < w := by omega
    rw [List.foldl_cons,crossing]
    simp only [push]
    split
    next close =>
      rw [ih more size]
      have eq := neighboring pos p before close
      unfold span at *
      omega
    next apart =>
      rw [ih more (by simpa using size),contribution size inside,
        distant pos p (by omega : b+w < x)]
      unfold span
      omega

theorem computed (inside : p < w) (order : xs.Pairwise (· ≤ ·)) :
    Steps.value (build w xs) p = ((misses (lineAt w p) xs).length : Int) := by
  cases xs with
  | nil => exact Steps.zero w p
  | cons x xs =>
    have init : push w (empty w) x = ⟨Array.replicate w 0,some (x,x),1⟩ := rfl
    rw [build,List.foldl_cons,init,exact_cluster inside order (by simp),Steps.zero,visits _ _ order]
    unfold span;omega

theorem all (w : Nat) (order : xs.Pairwise (· ≤ ·)) :
    prices (build w xs) = (List.range w).map fun p => ((misses (lineAt w p) xs).length : Int) := by
  have room : (build w xs).size = w := by
    rw [build,same_size,empty];simp
  rw [vector,room]
  apply List.map_congr_left
  exact fun _ ok => computed (List.mem_range.mp ok) order

end RCompress.Wire.Observation.Phase

namespace RCompress.Gzip.Subfields
open Wire.Observation Wire.Observation.Phase

structure Sweep where
  cursor : Nat
  cluster : Cluster

def Sweep.start (w : Nat) : Sweep := ⟨0,empty w⟩

def Sweep.move (w : Nat) (s : Sweep) (d : Descriptor) : Sweep :=
  ⟨s.cursor+d.width,((List.range 4).map (s.cursor+·)).foldl (push w) s.cluster⟩

def Sweep.run (w : Nat) (a : Array UInt8) : Option (Nat × List Int) := do
  let s ← indexed a (move w) (start w) 0 a.size
  return (s.cluster.groups,Steps.prices (finish w s.cluster))

theorem relocate (w : Nat) (s : Sweep) (xs : List Subfield) :
    ((xs.map project).foldl (Sweep.move w) s).cluster =
      ((marks xs).map (s.cursor+·)).foldl (push w) s.cluster := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.foldl_cons,ih,marks,List.map_append,List.map_map,List.foldl_append]
    simp [Sweep.move,Function.comp_def,project,Descriptor.width,size,Nat.add_assoc]

theorem all_prices {xs : List Subfield} (ok : valid xs) (w : Nat) :
    Sweep.run w (bytes xs).toArray =
      some (((marks xs).foldl (push w) (empty w)).groups,
        (List.range w).map fun p => ((misses (lineAt w p) (marks xs)).length : Int)) := by
  have hit : indexed (bytes xs).toArray (Sweep.move w) (Sweep.start w) 0 (bytes xs).toArray.size =
      some ((xs.map project).foldl (Sweep.move w) (Sweep.start w)) := by
    exact index_iff.mpr ⟨Nat.zero_le _,_,ok,by simp,rfl,[],by simp⟩
  rw [Sweep.run,hit,← Phase.all w (order xs)]
  simp [relocate,Sweep.start,build]

end RCompress.Gzip.Subfields

namespace RCompress.Gzip.Subfields
open Wire.Observation.Phase

def breaks (w : Nat) : Nat → List Nat → Nat
  | _,[] => 0
  | a,b::bs => (if b ≤ a+w then 0 else 1)+breaks w b bs

def cuts (w : Nat) : Nat → List Subfield → Nat
  | _,[] => 0
  | n,x::xs => (if n < w then 0 else 1)+cuts w x.data.length xs

theorem count_after (w : Nat) (xs : List Nat) (a b k : Nat) (t : Steps.Table) :
    (xs.foldl (push w) ⟨t,some (a,b),k⟩).groups = k+breaks w b xs := by
  induction xs generalizing a b k t with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,breaks]
    simp only [push]
    split <;> rw [ih] <;> omega

theorem breaks_offset (w i a : Nat) (xs : List Nat) :
    breaks w (i+a) (xs.map (i+·)) = breaks w a xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,breaks,breaks,ih]
    split <;> split <;> omega

variable {w : Nat}

theorem tail_cuts (pos : 0 < w) (n : Nat) (xs : List Subfield) :
    breaks w 3 ((marks xs).map ((4+n)+·)) = cuts w n xs := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    rw [marks,List.map_append,List.map_map,size]
    rw [← List.map_map]
    let b := 4+n
    let tail := (marks xs).map (4+x.data.length+·)
    change breaks w 3 ((b+0)::(b+1)::(b+2)::(b+3)::(tail.map (b+·))) = _
    rw [breaks,breaks,breaks,breaks,breaks_offset,ih,cuts]
    unfold b
    simp only [ite_eq_left (show 4+n+1 ≤ 4+n+0+w by omega),
      ite_eq_left (show 4+n+2 ≤ 4+n+1+w by omega),
      ite_eq_left (show 4+n+3 ≤ 4+n+2+w by omega)]
    split <;> split <;> omega

theorem groups {x : Subfield} {xs : List Subfield} (pos : 0 < w) :
    ((marks (x::xs)).foldl (push w) (empty w)).groups = 1+cuts w x.data.length xs := by
  rw [marks,size]
  let tail := (marks xs).map (4+x.data.length+·)
  change ((1::2::3::tail).foldl (push w) ⟨_,some (0,0),1⟩).groups = _
  rw [count_after,breaks,breaks,breaks,tail_cuts pos]
  simp [Nat.ne_of_gt pos,show 2 ≤ 1+w by omega,show 3 ≤ 2+w by omega]

theorem cut_bound (w n : Nat) (xs : List Subfield) :
    cuts w n xs ≤ xs.length ∧ w*cuts w n xs ≤ n+mass xs := by
  induction xs generalizing n with
  | nil => simp [mass,cuts]
  | cons x xs ih =>
    have remainder := ih x.data.length
    rw [cuts,List.length_cons,show mass (x::xs) = x.data.length+mass xs by simp [mass],Nat.mul_add]
    split <;> simp only [Nat.mul_zero,Nat.mul_one] <;> omega

theorem paid (pos : 0 < w) (xs : List Subfield) :
    let k := ((marks xs).foldl (push w) (empty w)).groups
    k ≤ xs.length ∧ 4*xs.length + w*(k-1) ≤ (bytes xs).length := by
  cases xs with
  | nil => simp [marks,empty,bytes]
  | cons x xs =>
    dsimp only
    rw [groups pos,account,List.length_cons,show mass (x::xs) = x.data.length+mass xs by simp [mass],
      Nat.add_sub_cancel_left]
    have := cut_bound w x.data.length xs
    omega

end RCompress.Gzip.Subfields
