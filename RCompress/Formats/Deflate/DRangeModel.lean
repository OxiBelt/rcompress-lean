import RCompress.Core.WeightedNumbering
import RCompress.Formats.Deflate.ReducedTariff

namespace RCompress.Deflate.Describe.Pulse

def Bank.residues (x : Bank) := x.a+x.b+x.c+x.d+x.e

def Bank.mass (x : Bank) := x.fixed + x.a + 2*x.b + 3*x.c + 4*x.d + 5*x.e + 6*x.full

def Bank.OK (x : Bank) :=
  x.residues ≤ x.fixed ∧ x.a+x.b ≤ x.full ∧ (x.fixed = 0 → x.full = 0)

def Bank.singles (x : Bank) := x.fixed-x.residues

def Bank.extra (x : Bank) := x.full-(x.a+x.b)

theorem Bank.close {x y : Bank} (a : x.OK) (b : y.OK) : (x.add y).OK := by
  simp only [OK,add,residues] at *
  omega

theorem Bank.part (x y : Bank) : (x.add y).mass = x.mass + y.mass := by
  unfold mass add;dsimp;omega

theorem Bank.admissible (m : Nat) : (entry m).OK ∧ (entry m).mass = m+1 ∧
    (entry m).residues ≤ 1 := by
  rw [entry]
  split
  · simp [OK,mass,residues]
  next =>
    have cases : m%6 = 0 ∨ m%6 = 1 ∨ m%6 = 2 ∨ m%6 = 3 ∨ m%6 = 4 ∨ m%6 = 5 := by omega
    rcases cases with h|h|h|h|h|h <;> simp [OK,mass,residues,h] <;> omega

theorem Bank.built (xs : List Batch) :
    (collect xs).OK ∧ (collect xs).mass = (xs.map Batch.size).sum ∧
      (collect xs).residues ≤ xs.length := by
  induction xs with
  | nil => simp [collect,OK,mass,residues]
  | cons b bs ih =>
    obtain ⟨ok,le,cap⟩ := admissible b.more
    rw [collect,part,le,ih.2.1]
    refine ⟨close ok ih.1,rfl,?_⟩
    have := ih.2.2
    simp only [residues,add,List.length_cons] at cap this ⊢
    omega

end RCompress.Deflate.Describe.Pulse

namespace RCompress.Deflate.Describe.Pulse.Bank

def base (x : Bank) :=
  Box.many x.singles 0 ++ Box.many x.a 7 ++ Box.many x.b 8 ++
    Box.many x.c 3 ++ Box.many x.d 4 ++ Box.many x.e 5

def extend (k : Nat) : List Batch → List Batch
  | [] => []
  | b::bs => ⟨b.value,b.more+6*k⟩::bs

def realize (x : Bank) := extend x.extra (base x)

theorem basic {x : Bank} (ok : x.OK) :
    collect (base x) = {x with full := x.a+x.b} := by
  have total : x.singles + x.a + x.b + x.c + x.d + x.e = x.fixed := by
    simp only [singles,OK,residues] at *;omega
  cases x
  simp [base,Box.append,Box.homogeneous,Box.multiply,entry,add]
  simpa only [Nat.add_assoc] using total

theorem over (m k : Nat) (allowed : m = 0 ∨ 3 ≤ m) :
    entry (m+6*k) = (entry m).add {full := k} := by
  rcases allowed with zero|big
  · subst m
    cases k with
    | zero => rfl
    | succ k =>
      have huge : ¬6*(k+1) < 3 := by omega
      simp [entry,huge,add]
  · have large : ¬m+6*k < 3 := by omega
    simp [entry,large,Nat.not_lt_of_ge big,add,Nat.add_mul_div_left]

theorem permitted (x : Bank) (y : Batch) (mem : y ∈ base x) :
    y.value = 8 ∧ (y.more = 0 ∨ 3 ≤ y.more) := by
  simp only [base,Box.many,List.mem_append,List.mem_replicate] at mem
  rcases mem with (((((h|h)|h)|h)|h)|h) <;> rw [h.2] <;> decide

theorem identity {x : Bank} (ok : x.OK) : collect x.realize = x := by
  have orig := basic ok
  unfold realize
  cases eq : x.base with
  | nil =>
    rw [eq,collect] at orig
    cases x
    simp [OK,residues] at orig ok
    simp [extend,collect]
    grind
  | cons b bs =>
    have change := over b.more x.extra (permitted x b (by rw [eq];simp)).2
    rw [eq,collect] at orig
    rw [extend,collect,change]
    have comm (u v z : Bank) : (u.add v).add z = (u.add z).add v := by
      simp only [add];congr 1 <;> omega
    rw [comm,orig]
    have left : x.a+x.b+x.extra = x.full := by unfold extra;have := ok.2.1;omega
    cases x
    simp [add,left]

end RCompress.Deflate.Describe.Pulse.Bank

namespace RCompress.Deflate.Describe.Pulse.Bank

def prices (premium : Bool) := if premium then [1,9,10,5,6,7,6] else [1,8,9,4,5,6,6]

def charge (x : Bank) (premium : Bool) :=
  x.mass + if premium then x.residues else 0

def coords (x : Bank) := [x.singles,x.a,x.b,x.c,x.d,x.e,x.extra]

def lift : List Nat → Bank
  | [h,a,b,c,d,e,f] => ⟨h+a+b+c+d+e,a,b,c,d,e,a+b+f⟩
  | _ => {}

def Domain (p : Bool) (n : Nat) (x : Bank) := x.OK ∧ x.charge p ≤ n

theorem realizable (x : Bank) (n : Nat) : Domain false n x ↔
    ∃ bs, collect bs = x ∧ (bs.map Batch.size).sum ≤ n := by
  simp only [Domain,charge,Bool.false_eq_true,↓reduceIte,Nat.add_zero]
  constructor
  · rintro ⟨ok,le⟩
    have hit := identity ok
    exact ⟨_,hit,by rw [← (built _).2.1,hit];exact le⟩
  · rintro ⟨bs,rfl,ok⟩
    exact ⟨(built _).1,by rw [(built _).2.1];exact ok⟩

theorem lift_coords {x : Bank} (ok : x.OK) : lift x.coords = x := by
  cases x
  simp [lift,coords,singles,extra,residues,OK] at *
  omega

theorem fits {p : Bool} {n : Nat} {h a b c d e f : Nat} :
    Weighted.Fits (prices p) n [h,a,b,c,d,e,f] ↔
    (lift [h,a,b,c,d,e,f]).charge p ≤ n := by
  cases p <;> simp [Weighted.Fits,Weighted.cost,prices,lift,charge,mass,residues] <;> omega

theorem forward {x : Bank} {p : Bool} {n : Nat} (ok : Domain p n x) :
    Weighted.Fits (prices p) n x.coords := by
  apply fits.mpr
  rw [show [x.singles,x.a,x.b,x.c,x.d,x.e,x.extra] = x.coords by rfl,lift_coords ok.1]
  exact ok.2

theorem structure_eq {p : Bool} {n : Nat} {xs : List Nat} (yes : Weighted.Fits (prices p) n xs) :
    ∃ h a b c d e f, xs = [h,a,b,c,d,e,f] := by
  have length : xs.length = 7 := by
    rw [Weighted.arity yes];cases p <;> rfl
  rcases xs with _|⟨h,_|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨f,_|rest⟩⟩⟩⟩⟩⟩⟩ <;> simp_all

end RCompress.Deflate.Describe.Pulse.Bank

namespace RCompress.Deflate.Describe.Pulse.Bank

def hole (i : Nat) := [0,0,0,0,0,0,i]

theorem available (p : Bool) {n i : Nat} (small : i ≤ n/6) :
    Weighted.Fits (prices p) n (hole i) := by
  rw [hole,fits]
  cases p <;> simp [charge,mass,residues,lift] <;> omega

theorem singleton (i n : Nat) (small : 6*i ≤ n) :
    Weighted.skip 6 [] n i = i := by
  induction i generalizing n with
  | zero => simp [Weighted.skip]
  | succ i ih =>
    have le : (i+1) * Weighted.cost 6 ≤ n := by simp [Weighted.cost];omega
    rw [Weighted.step_skip 6 [] n i le,Weighted.unit,ih _ (by simp [Weighted.cost];omega),
      Nat.add_comm]

theorem located (p : Bool) {n i : Nat} (small : i ≤ n/6) :
    Weighted.rank (prices p) n (hole i) = i := by
  have zero (w : Nat) (ws : List Nat) : Weighted.skip w ws n 0 = 0 := by simp [Weighted.skip]
  cases p <;> simp [hole,Weighted.rank,prices,zero,singleton _ n (by omega : 6*i ≤ n)]

theorem large (p : Bool) (n : Nat) : n/6 < Weighted.count (prices p) n := by
  have lt := Weighted.bound (available p (Nat.le_refl (n/6)))
  rwa [located _ (Nat.le_refl _)] at lt

theorem initial (p : Bool) {n i : Nat} (small : i ≤ n/6) :
    Weighted.unrank (prices p) n i = hole i := by
  have h := Weighted.decode (available p small)
  rwa [located p small] at h

theorem recover {p : Bool} {n i : Nat} (cap : i < Weighted.count (prices p) n)
    (ok : i = 0 ∨ n/6 < i) :
    let xs := Weighted.unrank (prices p) n i
    Domain p n (lift xs) ∧ (lift xs).coords = xs := by
  obtain ⟨fitsRow,eq⟩ := Weighted.select cap
  obtain ⟨h,a,b,c,d,e,f,form⟩ := structure_eq fitsRow
  rw [form] at fitsRow eq ⊢
  have fee := fits.mp fitsRow
  refine ⟨⟨?_,fee⟩,?_⟩
  · have live : h+a+b+c+d+e = 0 → f = 0 := by
      intro bad
      have zeros : h = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 := by omega
      obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := zeros
      have le : f ≤ n/6 := by
        cases p <;> simp [lift,charge,mass,residues] at fee <;> omega
      rw [show [0,0,0,0,0,0,f] = hole f by rfl,located p le] at eq
      omega
    simp [OK,lift,residues];omega
  · simp [coords,lift,singles,residues,extra];omega

end RCompress.Deflate.Describe.Pulse.Bank

namespace RCompress.Deflate.Describe.Pulse.Bank

def space (p : Bool) (n : Nat) := Weighted.count (prices p) n - n/6
def key (p : Bool) (n : Nat) (x : Bank) := Weighted.rank (prices p) n x.coords - n/6
def shift (n i : Nat) := if i = 0 then 0 else i+n/6
def unpackKey (p : Bool) (n i : Nat) := lift (Weighted.unrank (prices p) n (shift n i))

variable {x : Bank} {p : Bool} {n i : Nat}

theorem room (p : Bool) (n : Nat) : 0 < space p n := Nat.sub_pos_of_lt (large p n)

theorem range (ok : Domain p n x) : key p n x < space p n := by
  have := Weighted.bound (forward ok)
  have := large p n
  unfold key space
  omega

theorem shift_key (ok : Domain p n x) :
    shift n (key p n x) = Weighted.rank (prices p) n x.coords := by
  let j := Weighted.rank (prices p) n x.coords
  by_cases low : j ≤ n/6
  · have eq : x.coords = hole j := (Weighted.decode (forward ok)).symm.trans (initial p low)
    have zero : j = 0 := by
      simp [coords,hole,singles,residues,extra] at eq
      have valid := ok.1
      unfold OK residues at valid
      omega
    change shift n (j-n/6) = j
    simp [zero,shift]
  · change shift n (j-n/6) = j
    unfold shift
    split <;> omega

theorem inverse (ok : Domain p n x) : unpackKey p n (key p n x) = x := by
  rw [unpackKey,shift_key ok,Weighted.decode (forward ok),lift_coords ok.1]

theorem onto (le : i < space p n) :
    Domain p n (unpackKey p n i) ∧ key p n (unpackKey p n i) = i := by
  have cap : shift n i < Weighted.count (prices p) n := by
    unfold space at le
    unfold shift
    split <;> omega
  have ok : shift n i = 0 ∨ n/6 < shift n i := by
    unfold shift
    split <;> omega
  obtain ⟨admissible,eq⟩ := recover cap ok
  refine ⟨admissible,?_⟩
  rw [key,unpackKey,eq,(Weighted.select cap).2,shift]
  split <;> omega

def codes (p : Bool) (n : Nat) : Numbering {x // Domain p n x} where
  count := space p n
  positive := room p n
  rank x := key p n x.val
  unrank i := ⟨_,(onto (Nat.mod_lt i (room p n))).1⟩
  bound x := range x.property
  decode x := Subtype.ext (by simp only [Nat.mod_eq_of_lt (range x.property),inverse x.property])
  encode i hi := by simp only [Nat.mod_eq_of_lt hi,(onto hi).2]

theorem abstract_count : space false 318 = 1921277553 := by decide +kernel

theorem minimum (limit : Nat) (f : Bank → Nat) (k : Nat)
    (separate : ∀ a b, Domain false limit a → Domain false limit b →
      f a = f b → ∀ d r, a.read d r = b.read d r)
    (fits : ∀ a, Domain false limit a → f a < k) :
    space false limit ≤ k := by
  exact (codes false limit).minimum (fun x => f x.val)
    (fun a b eq => Subtype.ext (unique (iff_equal.mpr (separate _ _ a.property b.property eq))))
    k (fun a => fits _ a.property)

end RCompress.Deflate.Describe.Pulse.Bank
