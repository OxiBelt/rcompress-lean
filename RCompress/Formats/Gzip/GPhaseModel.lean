import RCompress.Formats.Gzip.SubfieldIntervals

namespace RCompress.Wire.Observation.Phase

def total : Nat → (Nat → Nat) → Nat
  | 0,_ => 0
  | n+1,f => total n f + f n

variable {w a b : Nat}

theorem add (n : Nat) (f g : Nat → Nat) :
    total n (fun p => f p + g p) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total,total,total,ih];omega

theorem constant (n y : Nat) : total n (fun _ => y) = n*y := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,Nat.succ_mul]

theorem forward (n : Nat) (f : Nat → Nat) :
    total n (fun p => f (p+1)) + f 0 = total n f + f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,total];omega

theorem floor_sum (pos : 0 < w) (x : Nat) : total w (fun p => lineAt w p x) = x := by
  induction x with
  | zero =>
    suffices ∀ n ≤ w, total n (fun p => lineAt w p 0) = 0 from this w (Nat.le_refl _)
    intro n
    induction n with
    | zero => intros;rfl
    | succ n ih =>
      intro le
      rw [total,ih (by omega),lineAt,Nat.add_zero,Nat.div_eq_of_lt le]
  | succ x ih =>
    have next := forward w (fun p => lineAt w p x)
    have eq : (fun p => lineAt w (p+1) x) = (fun p => lineAt w p (x+1)) := by
      funext p;unfold lineAt;congr 1;omega
    have last : lineAt w w x = lineAt w 0 x + 1 := by
      rw [lineAt,lineAt,Nat.zero_add,Nat.add_comm w,Nat.add_div_right _ pos]
    rw [eq,last,ih] at next
    omega

def change (w a b p : Nat) := if lineAt w p a < lineAt w p b then 1 else 0

theorem capped (pos : 0 < w) (order : a ≤ b) (p : Nat) :
    change w a b p + lineAt w p a = lineAt w p (min b (a+w)) := by
  have one : lineAt w p (a+w) = lineAt w p a + 1 := by
    rw [lineAt,lineAt,← Nat.add_assoc,Nat.add_div_right _ pos]
  have le := rises w p _ _ order
  unfold change
  by_cases gap : b ≤ a+w
  · rw [Nat.min_eq_left gap]
    have := rises w p _ _ gap
    split <;> omega
  · rw [Nat.min_eq_right (by omega)]
    have := rises w p (a+w) b (by omega)
    split <;> omega

theorem sum_change (pos : 0 < w) (order : a ≤ b) :
    total w (change w a b) = min w (b-a) := by
  have eq := add w (change w a b) (fun p => lineAt w p a)
  rw [show (fun p => change w a b p + lineAt w p a) =
    (fun p => lineAt w p (min b (a+w))) from funext (capped pos order),
    floor_sum pos,floor_sum pos] at eq
  omega

end RCompress.Wire.Observation.Phase

namespace RCompress.Wire.Observation.Phase

def crossing (w : Nat) : Nat → List Nat → Nat → Nat
  | _,[],_ => 0
  | a,b::bs,p => change w a b p + crossing w b bs p

def gaps (w : Nat) : Nat → List Nat → Nat
  | _,[] => 0
  | a,b::bs => min w (b-a) + gaps w b bs

variable {a w : Nat} {xs : List Nat}

theorem transitions (w p : Nat) (order : (a::xs).Pairwise (· ≤ ·)) :
    (pull 1 (lineAt w p a+1) (xs.map (lineAt w p))).length = crossing w a xs p := by
  induction xs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨lo,rest⟩ := List.pairwise_cons.mp order
    have le := rises w p a b (lo _ (List.mem_cons_self ..))
    rw [List.map_cons,pull,crossing,change]
    split
    next gt =>
      rw [List.length_cons,ih rest,ite_eq_left (show lineAt w p a < lineAt w p b from gt),Nat.add_comm]
    next lower =>
      rw [ite_eq_right (show ¬ lineAt w p a < lineAt w p b from lower),show lineAt w p a = lineAt w p b by omega,ih rest,Nat.zero_add]

theorem charge (pos : 0 < w) (order : (a::xs).Pairwise (· ≤ ·)) :
    total w (crossing w a xs) = gaps w a xs := by
  induction xs generalizing a with
  | nil => rw [show crossing w a [] = (fun _ => 0) from rfl,constant,Nat.mul_zero];rfl
  | cons b bs ih =>
    obtain ⟨lo,rest⟩ := List.pairwise_cons.mp order
    have eq : crossing w a (b::bs) =
        (fun p => change w a b p + crossing w b bs p) := rfl
    rw [eq,add,sum_change pos (lo _ (List.mem_cons_self ..)),ih rest,gaps]

theorem visits (w p : Nat) (order : (a::xs).Pairwise (· ≤ ·)) :
    (misses (lineAt w p) (a::xs)).length = 1 + crossing w a xs p := by
  rw [misses,List.map_cons,pull,ite_eq_left (Nat.zero_le _),List.length_cons,
    transitions w p order,Nat.add_comm]

theorem average (pos : 0 < w) (order : (a::xs).Pairwise (· ≤ ·)) :
    total w (fun p => (misses (lineAt w p) (a::xs)).length) = w + gaps w a xs := by
  rw [show (fun p => (misses (lineAt w p) (a::xs)).length) =
    (fun p => 1 + crossing w a xs p) from funext fun p => visits _ _ order,
    add,constant,charge pos order,Nat.mul_one]

end RCompress.Wire.Observation.Phase

namespace RCompress.Gzip.Subfields
open Wire.Observation Phase

def afterPrice (w : Nat) : Nat → List Subfield → Nat
  | _,[] => 0
  | n,x::xs => min w (n+1)+3+afterPrice w x.data.length xs

def sumPrice (w : Nat) : List Subfield → Nat
  | [] => 0
  | x::xs => w+3+afterPrice w x.data.length xs

theorem offset (w p : Nat) (xs : List Nat) (a : Nat) :
    gaps w (p+a) (xs.map (p+·)) = gaps w a xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,gaps,ih,gaps,Nat.add_sub_add_left]

theorem later {w : Nat} (pos : 0 < w) (n : Nat) (xs : List Subfield) :
    gaps w 3 ((marks xs).map ((4+n)+·)) = afterPrice w n xs := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    rw [marks,List.map_append,List.map_map]
    have eq : (fun i => 4+n+(x.bytes.length+i)) =
        ((4+n+·) ∘ (4+x.data.length+·)) := by funext i;simp [size]
    rw [show (4+n+·) ∘ (x.bytes.length+·) = (fun i => 4+n+(x.bytes.length+i)) from rfl,
      eq,← List.map_map]
    let b := 4+n
    let tail := (marks xs).map (4+x.data.length+·)
    change gaps w 3 ((b+0)::(b+1)::(b+2)::(b+3)::(tail.map (b+·))) = _
    rw [gaps,gaps,gaps,gaps,offset,ih,afterPrice]
    unfold b;omega

theorem formula {w : Nat} (pos : 0 < w) (xs : List Subfield) :
    total w (fun p => (misses (lineAt w p) (marks xs)).length) = sumPrice w xs := by
  cases xs with
  | nil =>
    change total w (fun _ => 0) = _
    rw [constant,Nat.mul_zero];rfl
  | cons x xs =>
    have sorted := order (x::xs)
    rw [marks,size] at sorted ⊢
    let tail := (marks xs).map (4+x.data.length+·)
    change List.Pairwise (· ≤ ·) (0::1::2::3::tail) at sorted
    change total w (fun p => (misses (lineAt w p) (0::1::2::3::tail)).length) = _
    rw [average pos sorted,gaps,gaps,gaps,later pos,sumPrice]
    omega

end RCompress.Gzip.Subfields

namespace RCompress.Gzip.Subfields
open Wire.Observation Phase

def running (w : Nat) (s : Option (Nat × Nat)) (x : Descriptor) :=
  let due := match s with
    | none => w
    | some (sum,n) => sum+min w (n+1)
  some (due+3,x.length)

def resultSum (s : Option (Nat × Nat)) := (s.getD (0,0)).1

def estimate (w : Nat) (bs : Array UInt8) :=
  (indexed bs (running w) none 0 bs.size).map resultSum

theorem more (w : Nat) (xs : List Subfield) (n acc : Nat) :
    resultSum ((xs.map project).foldl (running w) (some (acc,n))) =
      acc+afterPrice w n xs := by
  induction xs generalizing n acc with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.foldl_cons,running]
    rw [ih,afterPrice];simp only [project];omega

theorem fold (w : Nat) (xs : List Subfield) :
    resultSum ((xs.map project).foldl (running w) none) = sumPrice w xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    rw [List.map_cons,List.foldl_cons,running]
    rw [more];rfl

theorem average_eq {xs : List Subfield} (ok : valid xs) {w : Nat} (pos : 0 < w) :
    estimate w (bytes xs).toArray =
      some (total w (fun p => (misses (lineAt w p) (marks xs)).length)) := by
  have hit : indexed (bytes xs).toArray (running w) none 0 (bytes xs).toArray.size =
      some ((xs.map project).foldl (running w) none) := by
    exact index_iff.mpr ⟨Nat.zero_le _,_,ok,by simp,rfl,[],by simp⟩
  rw [estimate,hit,Option.map_some,fold,formula pos]

end RCompress.Gzip.Subfields
