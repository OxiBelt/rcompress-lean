import RCompress.Core.Numbering
import RCompress.Cost.JointHeader
import RCompress.Formats.Deflate.PriceQueries

namespace RCompress.Deflate.Describe.Pulse.Box

abbrev Point (k : Nat) := Fin k × Fin k × Fin k × Fin k × Fin k × Fin k × Fin k

def count (k : Nat) (pos : 0 < k) : Numbering (Point k) :=
  let a := Numbering.numbers k pos
  a.pair (a.pair (a.pair (a.pair (a.pair (a.pair a)))))

def row {k : Nat} (x : Point k) : Bank :=
  let (h,a,b,c,d,e,f) := x
  ⟨h.val+a.val+b.val+c.val+d.val+e.val+f.val,a,b,c,d,e,a.val+b.val+f.val⟩

def many (n m : Nat) := List.replicate n (Batch.mk 8 m)

def input {k : Nat} (x : Point k) : List Batch :=
  let (h,a,b,c,d,e,f) := x
  many h 0 ++ many a 7 ++ many b 8 ++ many c 3 ++ many d 4 ++ many e 5 ++ many f 6

def multiply (n : Nat) (v : Bank) : Bank :=
  ⟨n*v.fixed,n*v.a,n*v.b,n*v.c,n*v.d,n*v.e,n*v.full⟩

theorem append (a b : List Batch) :
    collect (a++b) = (collect a).add (collect b) := by
  induction a with
  | nil => simp [collect,Bank.add]
  | cons x xs ih =>
    simp only [List.cons_append,collect,ih,Bank.add,Nat.add_assoc]

theorem homogeneous (n m : Nat) : collect (many n m) = multiply n (entry m) := by
  unfold many
  induction n with
  | zero => simp [collect,multiply]
  | succ n ih =>
    rw [List.replicate_succ,collect,ih]
    simp only [multiply,Bank.add,Nat.succ_mul,Nat.add_comm]

theorem generated {k : Nat} (x : Point k) : collect (input x) = row x := by
  obtain ⟨h,a,b,c,d,e,f⟩ := x
  simp [input,append,homogeneous,entry,Bank.add,multiply,row,Nat.add_assoc]

theorem injective {k : Nat} {x y : Point k} (eq : row x = row y) : x = y := by
  obtain ⟨h,a,b,c,d,e,f⟩ := x
  obtain ⟨i,j,l,m,n,r,s⟩ := y
  simp [row] at eq
  obtain ⟨u,v,w,z,g,t,o⟩ := eq
  have fh : f = s := Fin.ext (by omega)
  have hi : h = i := Fin.ext (by omega)
  simp [hi,fh,Fin.ext v,Fin.ext w,Fin.ext z,Fin.ext g,Fin.ext t]

end RCompress.Deflate.Describe.Pulse.Box

namespace RCompress.Deflate.Describe.Pulse.Box

abbrev Tariff := Fin 8 × Fin 8

def answer (v : Bank) (t : Tariff) := v.read t.1 t.2
def digit (v : Bank) (t : Tariff) := ((answer v t).map (·+1)).getD 0

def limit (k : Nat) := 280*k+2

variable {k : Nat}

theorem rateBound (d : Fin 8) (r x : Nat) : cost d r x ≤ x*7 := by
  have le := Nat.mul_le_mul_left x (Nat.le_of_lt_succ d.isLt)
  rw [cost]
  split
  · exact le
  · exact Nat.le_trans (Nat.min_le_left ..) le

theorem upper (v : Bank) (t : Tariff) :
    v.eval t.1 t.2 ≤ v.fixed*7 + v.full*42 + v.a*7 + v.b*14 +
      v.c*21 + v.d*28 + v.e*35 := by
  have entry (n a : Nat) : n * cost t.1 t.2 a ≤ n * (a*7) :=
    Nat.mul_le_mul_left _ (rateBound ..)
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ t.1.isLt))
      (entry _ 6)) (entry _ 1)) (entry _ 2)) (entry _ 3)) (entry _ 4)) (entry _ 5)

theorem bound (x : Point k) (t : Tariff) : digit (row x) t < limit k := by
  have cap := upper (row x) t
  obtain ⟨h,a,b,c,d,e,f⟩ := x
  unfold limit
  rw [digit,answer,Bank.read]
  split
  · simp
  · rw [Option.map_some,Option.getD_some]
    apply Nat.lt_of_le_of_lt (Nat.add_le_add_right cap 1)
    simp only [row]
    omega

end RCompress.Deflate.Describe.Pulse.Box

namespace RCompress.Deflate.Describe.Pulse.Box

abbrev Policy := List Nat → Tariff

def history (plan : Policy) (v : Bank) : Nat → List Nat
  | 0 => []
  | n+1 =>
    let prev := history plan v n
    digit v (plan prev) :: prev

def key (base : Nat) : List Nat → Nat
  | [] => 0
  | x::xs => x + base * key base xs

def get (base i : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => i%base :: get base (i/base) n
termination_by n => n

variable {k : Nat}

theorem feasible (plan : Policy) (x : Point k) (n : Nat) :
    key (limit k) (history plan (row x) n) < (limit k)^n ∧
      get (limit k) (key (limit k) (history plan (row x) n)) n = history plan (row x) n := by
  have pos : 0 < limit k := by unfold limit;omega
  induction n with
  | zero => exact ⟨by simp [history,key],by rw [get,history]⟩
  | succ n ih =>
    have h := bound x (plan (history plan (row x) n))
    rw [history]
    rw [key,get,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt h,Nat.zero_add,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h,ih.2,Nat.pow_succ]
    exact ⟨(Nat.div_lt_iff_lt_mul pos).mp (by
      rw [Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt h,Nat.zero_add];exact ih.1),rfl⟩

theorem count_bound (plan : Policy) (pos : 0 < k) (n : Nat)
    (identify : ∀ x y : Point k, history plan (row x) n = history plan (row y) n → x = y) :
    (count k pos).count ≤ (limit k)^n := by
  apply (count k pos).minimum (fun x => key (limit k) (history plan (row x) n)) _ _
    (fun x => (feasible plan x n).1)
  intro x y eq
  exact identify x y (by
    rw [← (feasible plan x n).2,← (feasible plan y n).2]
    exact congrArg (fun j => get (limit k) j n) eq)

end RCompress.Deflate.Describe.Pulse.Box

namespace RCompress.Deflate.Describe.Pulse.Box

def side := 282^6+1

theorem more : (limit side)^6 < (count side (by decide)).count := by decide +kernel

/-- All queries may depend on previous responses. Inputs are
    unbounded collections of positive runs, without a wire cap. -/
theorem lower (plan : Policy) (n : Nat)
    (identifies : ∀ xs ys : List Batch,
      history plan (collect xs) n = history plan (collect ys) n →
      ∀ d r, (collect xs).read d r = (collect ys).read d r) : 7 ≤ n := by
  apply Nat.le_of_not_gt
  intro low
  have size := count_bound plan (show 0 < side by decide) n (by
    intro x y equal
    have full := identifies (input x) (input y)
    rw [generated,generated] at full
    exact injective (unique (iff_equal.mpr (full equal))))
  have cap := Nat.pow_le_pow_right (by decide +kernel : 0 < limit side)
    (show n ≤ 6 by omega)
  exact Nat.not_lt_of_le (Nat.le_trans size cap) more

theorem distinguish (plan : Policy) :
    ∃ xs ys, history plan (collect xs) 6 = history plan (collect ys) 6 ∧
      ∃ t ∈ probes, (collect xs).read t.1 t.2 ≠ (collect ys).read t.1 t.2 := by
  apply Classical.byContradiction
  intro no
  have enough := lower plan 6 (by
    intro xs ys agree
    apply iff_equal.mp
    intro t mem
    exact Classical.byContradiction (fun different => no ⟨xs,ys,agree,t,mem,different⟩))
  omega

def measurements : List Tariff := [(1,1),(1,2),(1,3),(1,4),(2,1),(2,2),(4,1)]
def menu : Policy := fun prior => (measurements[prior.length]?).getD (1,1)

theorem schedule (v : Bank) (n : Nat) :
    (history menu v n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [history,List.length_cons,ih]

theorem recorded (x y : Bank) (n : Nat) (eq : history menu x n = history menu y n) :
    ∀ i < n, ∀ t, measurements[i]? = some t → answer x t = answer y t := by
  induction n with
  | zero => intro _ h;omega
  | succ n ih =>
    rw [history,history] at eq
    obtain ⟨one,tail⟩ := List.cons.inj eq
    intro i small t hit
    by_cases past : i < n
    · exact ih tail i past t hit
    · have same : i = n := by omega
      subst i
      simp only [digit,menu,schedule,hit,Option.getD_some] at one
      cases left : answer x t <;> cases right : answer y t <;> simp [left,right] at one ⊢
      exact one

theorem upper_seven (x y : Bank) (eq : history menu x 7 = history menu y 7) : x = y := by
  have shape : probes = measurements.map (fun t => (t.1.val,t.2.val)) := rfl
  apply unique
  intro t seen
  rw [shape] at seen
  obtain ⟨u,mem,rfl⟩ := List.mem_map.mp seen
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
  exact recorded x y 7 eq i (List.getElem?_eq_some_iff.mp hit).choose _ hit

end RCompress.Deflate.Describe.Pulse.Box
