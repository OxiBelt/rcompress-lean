import RCompress.Algorithms.Waves.SetupEnvelope
import RCompress.Algorithms.Waves.PreorderPruning

namespace RCompress.LZ.Wave.Shortcut.Bands.Setup

structure Mix where
  first : Nat
  last : Nat
  flags : List Bool
  deriving Repr, DecidableEq, Inhabited

def Mix.peak (x : Mix) := max x.first x.last

def order : Preference Mix where
  le x y := x.first ≤ y.first ∧ x.last ≤ y.last
  dec := fun _ _ => inferInstance
  refl _ := ⟨Nat.le_refl _,Nat.le_refl _⟩
  trans := by intros;omega

def Real (js : List Job) (lo hi : Nat) (x : Mix) :=
  x.flags.length = js.length ∧ x.first = loss js lo x.flags ∧ x.last = loss js hi x.flags

def add (j : Job) (lo hi : Nat) (r : Bool) (x : Mix) : Mix :=
  ⟨fee j lo r - ideal j lo + x.first,fee j hi r - ideal j hi + x.last,r::x.flags⟩

def step (j : Job) (lo hi : Nat) (xs : List Mix) :=
  xs.flatMap fun x => [add j lo hi false x,add j lo hi true x]

def solve (lo hi : Nat) : List Job → List Mix
  | [] => [⟨0,0,[]⟩]
  | j::js => order.prune (step j lo hi (solve lo hi js))

variable {lo hi : Nat} {x y : Mix} {js : List Job} {j : Job} {xs : List Mix}

theorem valid_add (valid : Real js lo hi x) (j : Job) (r : Bool) :
    Real (j::js) lo hi (add j lo hi r x) := by
  obtain ⟨size,one,two⟩ := valid
  simp only [Real,add,List.length_cons,size,one,two,loss_cons _ _ _ size,and_self]

theorem factor (live : Real (j::js) lo hi y) :
    ∃ r z, Real js lo hi z ∧ y = add j lo hi r z := by
  obtain ⟨a,b,fs⟩ := y
  obtain ⟨len,eq,more⟩ := live
  cases fs with
  | nil => contradiction
  | cons r tail =>
    have size : tail.length = js.length := Nat.succ.inj len
    refine ⟨r,⟨loss js lo tail,loss js hi tail,tail⟩,⟨size,rfl,rfl⟩,?_⟩
    simp only [loss_cons _ _ _ size] at eq more
    exact by cases eq;cases more;rfl

theorem mem_step : y ∈ step j lo hi xs ↔ ∃ r x, x ∈ xs ∧ add j lo hi r x = y := by
  simp only [step,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨x,mem,h|h⟩
    · exact ⟨false,x,mem,h.symm⟩
    · exact ⟨true,x,mem,h.symm⟩
  · rintro ⟨r,x,mem,rfl⟩
    exact ⟨x,mem,by cases r <;> simp⟩

theorem preserves (le : order.le x y) (j : Job) (lo hi : Nat) (r : Bool) :
    order.le (add j lo hi r x) (add j lo hi r y) :=
  ⟨Nat.add_le_add_left le.1 _,Nat.add_le_add_left le.2 _⟩

theorem frontier (lo hi : Nat) (js : List Job) :
    order.Frontier (Real js lo hi) (solve lo hi js) := by
  induction js with
  | nil =>
    rw [solve]
    refine ⟨?_,?_,by simp⟩
    · intro x h;obtain rfl := List.mem_singleton.mp h;exact ⟨rfl,rfl,rfl⟩
    · intro x _
      exact ⟨_,List.mem_singleton.mpr rfl,Nat.zero_le _,Nat.zero_le _⟩
  | cons j js ih =>
    rw [solve]
    apply order.prune_ok
    · intro y hit
      obtain ⟨r,x,mem,rfl⟩ := mem_step.mp hit
      exact valid_add (ih.valid x mem) j r
    · intro y live
      obtain ⟨r,z,ok,rfl⟩ := factor live
      obtain ⟨x,mem,le⟩ := ih.covers z ok
      exact ⟨_,mem_step.mpr ⟨r,x,mem,rfl⟩,preserves le _ _ _ _⟩

end RCompress.LZ.Wave.Shortcut.Bands.Setup

namespace RCompress.LZ.Wave.Shortcut.Bands.Setup

def Pair (js : List Job) (lo hi a b : Nat) :=
  ∃ fs : List Bool, fs.length = js.length ∧ loss js lo fs = a ∧ loss js hi fs = b

def Efficient (js : List Job) (lo hi a b : Nat) :=
  Pair js lo hi a b ∧ ∀ c d, Pair js lo hi c d → c ≤ a → d ≤ b → c = a ∧ d = b

def points (js : List Job) (lo hi : Nat) :=
  (solve lo hi js).map fun x => (x.first,x.last)

variable {lo hi a b : Nat} {js : List Job} {x : Mix}

theorem optimal_points : (a,b) ∈ points js lo hi ↔ Efficient js lo hi a b := by
  have ok := frontier lo hi js
  rw [points,List.mem_map]
  constructor
  · rintro ⟨x,mem,eq⟩
    cases eq
    have ⟨len,l,r⟩ := ok.valid _ mem
    refine ⟨⟨x.flags,len,l.symm,r.symm⟩,?_⟩
    rintro c d ⟨fs,size,left,right⟩ le ge
    obtain ⟨z,hit,low⟩ := ok.covers ⟨c,d,fs⟩ ⟨size,left.symm,right.symm⟩
    have eq := order.unique ok.separate hit mem (order.trans low ⟨le,ge⟩)
    subst z
    exact ⟨Nat.le_antisymm le low.1,Nat.le_antisymm ge low.2⟩
  · rintro ⟨⟨fs,size,left,right⟩,best⟩
    obtain ⟨z,hit,low⟩ := ok.covers ⟨a,b,fs⟩ ⟨size,left.symm,right.symm⟩
    have ⟨len,l,r⟩ := ok.valid _ hit
    obtain ⟨l,r⟩ := best z.first z.last ⟨_,len,l.symm,r.symm⟩ low.1 low.2
    exact ⟨z,hit,Prod.ext l r⟩

theorem distinct (js : List Job) (lo hi : Nat) :
    ((solve lo hi js).map Mix.first).Nodup ∧ ((solve lo hi js).map Mix.last).Nodup := by
  simp only [List.Nodup,List.pairwise_map]
  have sep := (frontier lo hi js).separate
  constructor <;> apply sep.imp <;> intro a b sep
  all_goals
    change ¬(a.first ≤ b.first ∧ a.last ≤ b.last) ∧
      ¬(b.first ≤ a.first ∧ b.last ≤ a.last) at sep
    omega

theorem axis (hit : x ∈ solve lo hi js) :
    x.first ≤ loss js lo (adapt js hi) ∧ x.last ≤ loss js hi (adapt js lo) := by
  have yes := (optimal_points (a := x.first) (b := x.last)).mp
    (List.mem_map.mpr ⟨x,hit,rfl⟩)
  have exact (k : Nat) : loss js k (adapt js k) = 0 := by
    rw [loss,(optimal js k).2,Nat.sub_self]
  constructor
  · apply Nat.le_of_not_gt;intro bad
    have pair : Pair js lo hi (loss js lo (adapt js hi)) 0 :=
      ⟨_,(optimal js hi).1,rfl,exact hi⟩
    exact Nat.ne_of_lt bad (yes.2 _ _ pair (Nat.le_of_lt bad) (Nat.zero_le _)).1
  · apply Nat.le_of_not_gt;intro bad
    have pair : Pair js lo hi 0 (loss js hi (adapt js lo)) :=
      ⟨_,(optimal js lo).1,exact lo,rfl⟩
    exact Nat.ne_of_lt bad (yes.2 _ _ pair (Nat.zero_le _) (Nat.le_of_lt bad)).2

theorem bound (js : List Job) (lo hi : Nat) :
    (solve lo hi js).length ≤ min (loss js lo (adapt js hi)) (loss js hi (adapt js lo)) + 1 := by
  have left := (distinct js lo hi).1.length_le_of_subset
    (l₂ := List.range (loss js lo (adapt js hi) + 1)) (by
      intro k mem
      obtain ⟨z,hit,rfl⟩ := List.mem_map.mp mem
      exact List.mem_range.mpr (Nat.lt_succ_of_le (axis hit).1))
  have right := (distinct js lo hi).2.length_le_of_subset
    (l₂ := List.range (loss js hi (adapt js lo) + 1)) (by
      intro k mem
      obtain ⟨z,hit,rfl⟩ := List.mem_map.mp mem
      exact List.mem_range.mpr (Nat.lt_succ_of_le (axis hit).2))
  rw [List.length_map,List.length_range] at left right
  omega

end RCompress.LZ.Wave.Shortcut.Bands.Setup
