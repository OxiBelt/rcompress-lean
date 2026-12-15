import RCompress.Algorithms.Waves.GraphEnvelope

namespace RCompress.LZ.Wave.Direct.Shape

def act (w cap n d i : Nat) :=
  Period.transfer w cap d n ⟨0,i⟩

def cut (w cap n d : Nat) := (Back.copy w cap d n Back.empty).room

def price (w cap n d : Nat) := (Back.copy w cap d n Back.empty).price

variable {w cap n d i j : Nat}

theorem range (wide : 0 < w) (cap n d : Nat) : cut w cap n d < w :=
  (Back.copy_good (Back.initial wide) cap d n).1

theorem charges (wide : 0 < w) (pos : 0 < d) (live : 0 < i) (cap n : Nat) :
    (act w cap n d i).issued =
      if i ≤ cut w cap n d then price w cap n d-1 else price w cap n d := by
  have eq := Back.copy_value (Back.initial wide) (a := ⟨0,i⟩) live pos cap n
  rw [Back.value_empty,Back.value] at eq
  rw [show (Carry.mk 0 i).issued = 0 from rfl,Nat.zero_add] at eq
  exact eq.symm

theorem rising (wide : 0 < w) (pos : 0 < d) (live : 0 < i) (le : i ≤ j) (cap n : Nat) :
    (act w cap n d i).issued ≤ (act w cap n d j).issued := by
  rw [charges wide pos live,charges wide pos (Nat.lt_of_lt_of_le live le)]
  split <;> split <;> omega

theorem offset (k u v : Nat) (eq : u/k = v/k) :
    u%k+v = v%k+u := by
  have a := Nat.div_add_mod u k
  have b := Nat.div_add_mod v k
  rw [eq] at a;omega

/-- On one charge plateau, occupancy is affine in the incoming
    occupancy clipped by the first-period capacity. -/
theorem plateau (len : 0 < n)
    (eq : (act w cap n d i).issued = (act w cap n d j).issued) :
    (act w cap n d i).used + min j (min w d) =
    (act w cap n d j).used + min i (min w d) := by
  let D := min w d
  let k := Period.steady w cap d
  change (Back.send D k n ⟨0,i⟩).issued = (Back.send D k n ⟨0,j⟩).issued at eq
  change (Back.send D k n ⟨0,i⟩).used + min j D =
    (Back.send D k n ⟨0,j⟩).used + min i D
  by_cases a : n ≤ D-i <;> by_cases b : n ≤ D-j <;>
    simp only [Back.send,a,b,ite_true,ite_false,charge,Nat.zero_add] at eq ⊢
  · omega
  · exact (Nat.succ_ne_zero _ eq.symm).elim
  · exact (Nat.succ_ne_zero _ eq).elim
  · have shift := offset k (n-(D-i)-1) (n-(D-j)-1) (Nat.succ.inj eq)
    omega

end RCompress.LZ.Wave.Direct.Shape

namespace RCompress.LZ.Wave.Direct.Shape

variable {w cap n d e i j : Nat}

theorem crossing {a b : Nat} (le : a ≤ b) (range : i ≤ j) :
    min j a + min i b ≤ min i a + min j b := by omega

theorem fromEnd (wide : 0 < w) (pos : 0 < d) (len : 0 < n)
    (first : min w e ≤ min w d) (live : 0 < i) (le : i ≤ j)
    (level : (act w cap n e i).issued = (act w cap n e j).issued)
    (test : Better (act w cap n d j) (act w cap n e j)) :
    Better (act w cap n d i) (act w cap n e i) := by
  have monotone := rising wide pos live le cap n
  have upper := test.cost
  by_cases same : (act w cap n d i).issued = (act w cap n d j).issued
  · have a := plateau len same
    have b := plateau len level
    have gap := crossing first le
    unfold Better at test ⊢;omega
  · exact .inl (by omega)

theorem fromStart (wide : 0 < w) (pos : 0 < e) (len : 0 < n)
    (first : min w d ≤ min w e) (live : 0 < i) (le : i ≤ j)
    (level : (act w cap n d i).issued = (act w cap n d j).issued)
    (test : Better (act w cap n d i) (act w cap n e i)) :
    Better (act w cap n d j) (act w cap n e j) := by
  have monotone := rising wide pos live le cap n
  have upper := test.cost
  by_cases same : (act w cap n e i).issued = (act w cap n e j).issued
  · have a := plateau len level
    have b := plateau len same
    have gap := crossing first le
    unfold Better at test ⊢;omega
  · exact .inl (by omega)

end RCompress.LZ.Wave.Direct.Shape
