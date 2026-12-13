import RCompress.Prefix.Coin

/-! Independent objective and the map from a row-selection profile
    to per-symbol widths. Bits are depths, and area counts slots at
    the deepest level. A zero denotes a root leaf here. -/
namespace RCompress.PrefixCode.PM

def area (bits : Nat) (lengths : List Nat) := (lengths.map (fun l => 2^(bits-l))).sum

def pathCost (weights lengths : List Nat) := (List.zipWith (· * ·) weights lengths).sum

structure Kraft (n bits : Nat) (lengths : List Nat) : Prop where
  size : lengths.length = n
  depth : ∀ k ∈ lengths, k ≤ bits
  space : area bits lengths ≤ 2^bits

def occupied (ns : List Nat) := (ns.filter (fun k => 0 < k)).length

def column (ns : List Nat) := ns.map fun k => min 1 k

def dec (ns : List Nat) := ns.map fun k => k-1

def widths : Nat → List Nat → List Nat
  | 0,_ => []
  | n+1,ns => occupied ns :: widths n (dec ns)

variable {ns : List Nat} {n b k : Nat}

@[simp] theorem area_cons (n x : Nat) (xs : List Nat) :
    area n (x::xs) = 2^(n-x)+area n xs := rfl

@[simp] theorem path_cons (a b : Nat) (xs ys : List Nat) :
    pathCost (a::xs) (b::ys) = a*b + pathCost xs ys := rfl

@[simp] theorem width_size (n : Nat) (ns : List Nat) : (widths n ns).length = n := by
  induction n generalizing ns <;> simp [widths, *]

@[simp] theorem dec_size (ns : List Nat) : (dec ns).length = ns.length := by simp [dec]

theorem limited (n : Nat) (ns : List Nat) : ∀ k ∈ widths n ns, k ≤ ns.length := by
  induction n generalizing ns with
  | zero => simp [widths]
  | succ n ih =>
    rw [widths,List.forall_mem_cons]
    exact ⟨List.length_filter_le ..,by simpa only [dec_size] using ih (dec ns)⟩

theorem peel (ns : List Nat) : mass ns = mass (column ns) + mass (dec ns) := by
  induction ns with
  | nil => rfl
  | cons v ns ih =>
    simp only [mass,column,dec,List.map_cons] at ih ⊢
    omega

/-- Putting a column's selected coins at the highest denominations
    maximizes its mass, even if the original choices were disjoint. -/
theorem high_mass (ns : List Nat) :
    mass (column ns) + 2^(ns.length-occupied ns) ≤ 2^ns.length := by
  induction ns with
  | nil => simp [column,mass,occupied]
  | cons v ns ih =>
    have lim : occupied ns ≤ ns.length := List.length_filter_le ..
    have pos := Nat.two_pow_pos (ns.length-occupied ns)
    rw [List.length_cons,Nat.pow_succ]
    cases v with
    | zero =>
      rw [show occupied (0::ns) = occupied ns by simp [occupied],
        show ns.length+1-occupied ns = ns.length-occupied ns+1 by omega,Nat.pow_succ]
      change 0+2*mass (column ns)+_ ≤ _
      omega
    | succ v =>
      rw [show occupied ((v+1)::ns) = occupied ns+1 by simp [occupied],
        Nat.add_sub_add_right]
      change 1+2*mass (column ns)+_ ≤ _
      omega

theorem peel_cost (x : Nat) (xs ns : Prices) :
    cost (x::xs) ns = x*occupied ns + cost xs (dec ns) := by
  induction ns with
  | nil => simp [cost,occupied,dec]
  | cons v ns ih =>
    cases v with
    | zero =>
      simpa [cost,occupied,dec] using ih
    | succ v =>
      rw [show occupied ((v+1)::ns) = occupied ns + 1 by simp [occupied],Nat.mul_succ]
      simp only [cost,dec,List.map_cons,List.sum_cons,fee_cons,Nat.add_sub_cancel] at ih ⊢
      omega

theorem reconstruction (xs ns : Prices) :
    pathCost xs (widths xs.length ns) = cost xs ns := by
  induction xs generalizing ns with
  | nil => induction ns <;> simp_all [pathCost,cost,widths]
  | cons x xs ih => rw [List.length_cons,widths,path_cons,ih,peel_cost]

theorem accounting (n : Nat) (ns : List Nat) (fit : ∀ i ∈ ns, i ≤ n) :
    mass ns + area ns.length (widths n ns) ≤ n * 2^ns.length := by
  induction n generalizing ns with
  | zero =>
    have none : mass ns = 0 := by
      induction ns with
      | nil => rfl
      | cons k ns ih =>
        obtain ⟨first,rest⟩ := List.forall_mem_cons.mp fit
        rw [mass,ih rest];omega
    simp [widths,area,none]
  | succ n ih =>
    have tail : ∀ i ∈ dec ns, i ≤ n := by
      intro i mem
      obtain ⟨j,h,rfl⟩ := List.mem_map.mp mem
      have := fit j h
      omega
    have lower := ih _ tail
    rw [dec_size] at lower
    have col := high_mass ns
    rw [widths,area_cons,Nat.succ_mul]
    have := peel ns
    omega

theorem kraft_of_admitted (ok : Admitted n b ns) : Kraft n b (widths n ns) := by
  obtain ⟨size,fit,total⟩ := ok
  have acc := accounting n ns fit
  rw [size] at acc
  rw [Nat.sub_mul,Nat.one_mul] at total
  exact ⟨width_size n ns,by rw [← size];exact limited n ns,by omega⟩

end RCompress.PrefixCode.PM
