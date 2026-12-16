import RCompress.Formats.Zstd.Reverse.BoundarySpace

namespace RCompress.Zstd.Backward.Alphabet

def fields (ds : List Nat) := none :: ds.map some

def plain (ds : List Nat) : List (Cube × Link) :=
  let f := fields ds
  f.flatMap fun x => f.flatMap fun y => f.map fun z => (⟨x,y,z⟩,.same)

def first (ds : List Nat) : List (Cube × Link) :=
  let f := fields ds
  ds.flatMap fun d => (f.erase (some d)).flatMap fun y =>
    f.map fun z => (⟨some d,y,z⟩,.firstPair)

def second (ds : List Nat) : List (Cube × Link) :=
  let f := fields ds
  ds.flatMap fun d => (f.erase (some d)).flatMap fun z =>
    f.map fun x => (⟨x,some d,z⟩,.lastPair)

def third (ds : List Nat) : List (Cube × Link) :=
  let f := fields ds
  ds.flatMap fun d => f.flatMap fun y => f.map fun x => (⟨x,y,some d⟩,.minus)

def menu (ds : List Nat) := plain ds ++ (first ds ++ (second ds ++ third ds))

def bound (n : Nat) :=
  let m := n+1
  m*(m*m) + (n*(n*m) + (n*(n*m) + n*(m*m)))

theorem cardinal {α β : Type} {f : α → List β} {m : Nat} {xs : List α}
    (ok : ∀ x ∈ xs, (f x).length = m) : (xs.flatMap f).length = xs.length*m := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    rw [List.flatMap_cons,List.length_append,ok y List.mem_cons_self,
      ih (fun x h => ok x (List.mem_cons_of_mem y h)),List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem field_size (ds : List Nat) : (fields ds).length = ds.length+1 := by simp [fields]

theorem fewer {d : Nat} {ds : List Nat} (mem : d ∈ ds) :
    ((fields ds).erase (some d)).length = ds.length := by
  rw [List.length_erase_of_mem (show some d ∈ fields ds by simp [fields,mem]),field_size]
  rfl

theorem size (ds : List Nat) : (menu ds).length = bound ds.length := by
  let n := ds.length
  let m := n+1
  have a : (plain ds).length = m*(m*m) := by
    rw [plain,cardinal (m := m*m) (by
      intro x _
      rw [cardinal (m := m) (by intro y _;rw [List.length_map,field_size]),field_size]),
      field_size]
  have b : (first ds).length = n*(n*m) := by
    apply cardinal
    intro d hd
    rw [cardinal (m := m) (by intro x _;rw [List.length_map,field_size]),fewer hd]
  have c : (second ds).length = n*(n*m) := by
    apply cardinal
    intro d hd
    rw [cardinal (m := m) (by intro x _;rw [List.length_map,field_size]),fewer hd]
  have e : (third ds).length = n*(m*m) := by
    apply cardinal
    intro d _
    rw [cardinal (m := m) (by intro x _;rw [List.length_map,field_size]),field_size]
  rw [menu,List.length_append,List.length_append,List.length_append,a,b,c,e]
  rfl

theorem field_mem {x : Option Nat} {ds : List Nat} :
    x ∈ fields ds ↔ InField (· ∈ ds) x := by
  cases x <;> simp [fields,InField]

theorem ordinary {ds : List Nat} {q : Cube} {k : Link}
    (valid : q.Inside (· ∈ ds)) (allowed : Kinded q k) : (q,k) ∈ menu ds := by
  obtain ⟨x,y,z⟩ := q
  obtain ⟨a,b,c⟩ := valid
  have hx := field_mem.mpr a
  have hy := field_mem.mpr b
  have hz := field_mem.mpr c
  rw [menu,List.mem_append,List.mem_append,List.mem_append]
  cases k with
  | same =>
    exact .inl (List.mem_flatMap.mpr ⟨_,hx,List.mem_flatMap.mpr ⟨_,hy,
      List.mem_map.mpr ⟨_,hz,rfl⟩⟩⟩)
  | firstPair =>
    change x.isSome ∧ x ≠ y at allowed
    obtain ⟨d,rfl⟩ := Option.isSome_iff_exists.mp allowed.1
    have rest := (List.mem_erase_of_ne (Ne.symm allowed.2)).mpr hy
    exact .inr (.inl (List.mem_flatMap.mpr ⟨d,a d rfl,List.mem_flatMap.mpr
      ⟨y,rest,List.mem_map.mpr ⟨z,hz,rfl⟩⟩⟩))
  | lastPair =>
    change y.isSome ∧ y ≠ z at allowed
    obtain ⟨d,rfl⟩ := Option.isSome_iff_exists.mp allowed.1
    have rest := (List.mem_erase_of_ne (Ne.symm allowed.2)).mpr hz
    exact .inr (.inr (.inl (List.mem_flatMap.mpr ⟨d,b d rfl,List.mem_flatMap.mpr
      ⟨z,rest,List.mem_map.mpr ⟨x,hx,rfl⟩⟩⟩)))
  | minus =>
    change z.isSome at allowed
    obtain ⟨d,rfl⟩ := Option.isSome_iff_exists.mp allowed
    exact .inr (.inr (.inr (List.mem_flatMap.mpr ⟨d,c d rfl,List.mem_flatMap.mpr
      ⟨y,hy,List.mem_map.mpr ⟨x,hx,rfl⟩⟩⟩)))

end RCompress.Zstd.Backward.Alphabet
