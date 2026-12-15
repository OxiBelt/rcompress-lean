import RCompress.Formats.Deflate.JointBandLimit

namespace RCompress.Deflate.JointFixed.Buckets

/-- Keep the largest capacity on a short-price key and the
    smallest distance on the single far key. -/
def merge (w i d : Nat) : Option Nat → Nat
  | none => d
  | some old => if i = farKey w then min d old else max d old

def Covers (w x y : Nat) := distance x ≤ distance y ∧ min w y ≤ min w x

variable {w i d e x y : Nat}

theorem Covers.refl (w x : Nat) : Covers w x x := ⟨Nat.le_refl _,Nat.le_refl _⟩

theorem Covers.trans {z : Nat} (a : Covers w x y) (b : Covers w y z) :
    Covers w x z := ⟨Nat.le_trans a.1 b.1,Nat.le_trans b.2 a.2⟩

def InSlot (w i d : Nat) := 0 < d ∧ d ≤ 32768 ∧ index w d = i

theorem split (ok : InSlot w i d) :
    (i = farKey w ∧ w ≤ d) ∨ (i ≠ farKey w ∧ d < w ∧ distance d = i) := by
  obtain ⟨pos,hi,rfl⟩ := ok
  rw [index]
  split
  next low =>
    have h := short_index pos hi low
    exact .inr ⟨Nat.ne_of_lt h,low,extra_eq pos hi⟩
  next low => exact .inl ⟨rfl,Nat.le_of_not_gt low⟩

theorem combine (a : InSlot w i d) (b : InSlot w i e) :
    let k := merge w i d (some e)
    (k = d ∨ k = e) ∧ Covers w k d ∧ Covers w k e := by
  have left := split a
  have right := split b
  have lo := a.1
  have hi := b.1
  simp only [merge,Covers]
  split
  next far =>
    have one := mono (d := min d e) (by omega) (Nat.min_le_left ..) a.2.1
    have two := mono (d := min d e) (by omega) (Nat.min_le_right ..) b.2.1
    omega
  next near =>
    have eq : distance (max d e) = i := by
      rcases Nat.le_total d e with h|h
      · rw [Nat.max_eq_right h];omega
      · rw [Nat.max_eq_left h];omega
    omega

end RCompress.Deflate.JointFixed.Buckets

namespace RCompress.Deflate.JointFixed.Buckets

abbrev Bank := Array (Option Nat)

def put (w : Nat) (q : Bank) (d : Nat) : Bank :=
  let i := index w d
  q.setIfInBounds i (some (merge w i d (q[i]?.getD none)))

def build (w : Nat) (ds : List Nat) :=
  ds.foldl (put w) (Array.replicate (farKey w+1) none)

def select (w : Nat) (ds : List Nat) := (build w ds).toList.filterMap id

structure Valid (w : Nat) (ds : List Nat) (q : Bank) : Prop where
  size : q.size = farKey w+1
  inside : ∀ i k, q[i]? = some (some k) → k ∈ ds ∧ InSlot w i k
  complete : ∀ d ∈ ds, ∃ k, q[index w d]? = some (some k) ∧ Covers w k d

variable {w d : Nat} {ds : List Nat} {q : Bank}

theorem start (w : Nat) : Valid w [] (Array.replicate (farKey w+1) none) := by
  refine ⟨Array.size_replicate,?_,by simp⟩
  intro i k hit
  rw [Array.getElem?_replicate] at hit
  split at hit <;> cases hit

theorem update (ok : Valid w ds q) (pos : 0 < d) (room : d ≤ 32768) :
    Valid w (d::ds) (put w q d) := by
  let i := index w d
  let k := merge w i d (q[i]?.getD none)
  have low : i < q.size := by rw [ok.size];exact Nat.lt_succ_of_le (index_bound pos room _)
  have head : (put w q d)[i]? = some (some k) := by
    rw [put,Array.getElem?_setIfInBounds_self,ite_eq_left low]
  have next (j : Nat) (ne : i ≠ j) : (put w q d)[j]? = q[j]? :=
    Array.getElem?_setIfInBounds_ne ne
  have active : InSlot w i d := ⟨pos,room,rfl⟩
  have result : (k ∈ d::ds ∧ InSlot w i k) ∧ Covers w k d ∧
      ∀ x, q[i]? = some (some x) → Covers w k x := by
    have atI := List.getElem?_eq_getElem (l := q.toList) (i := i) (by simp [low])
    rw [Array.getElem?_toList] at atI
    generalize q.toList[i] = v at atI
    cases v with
    | none =>
      have same : k = d := by simp [k,atI,merge]
      rw [same]
      exact ⟨⟨List.mem_cons_self,active⟩,.refl ..,fun x h => by rw [atI] at h;cases h⟩
    | some old =>
      have ⟨mem,prior⟩ := ok.inside i old atI
      have ⟨source,one,two⟩ := combine active prior
      have same : k = merge w i d (some old) := by simp [k,atI]
      rw [same]
      refine ⟨?_,one,?_⟩
      · rcases source with eq|eq
        · rw [eq];exact ⟨List.mem_cons_self,active⟩
        · rw [eq];exact ⟨List.mem_cons_of_mem _ mem,prior⟩
      · intro x h;rw [atI] at h;cases h;exact two
  refine ⟨by rw [put,Array.size_setIfInBounds,ok.size],?_,?_⟩
  · intro j x hit
    by_cases same : i = j
    · subst j;rw [head] at hit;cases hit;exact result.1
    · rw [next j same] at hit
      have ⟨mem,valid⟩ := ok.inside _ _ hit
      exact ⟨List.mem_cons_of_mem _ mem,valid⟩
  · intro x hit
    rcases List.mem_cons.mp hit with eq|mem
    · subst x;exact ⟨_,head,result.2.1⟩
    · obtain ⟨y,h,le⟩ := ok.complete _ mem
      by_cases same : i = index w x
      · rw [← same] at h ⊢
        exact ⟨_,head,(result.2.2 _ h).trans le⟩
      · exact ⟨_,(next _ same).trans h,le⟩

end RCompress.Deflate.JointFixed.Buckets

namespace RCompress.Deflate.JointFixed.Buckets

variable {w : Nat} {ds : List Nat}

def Legal (ds : List Nat) := ∀ d ∈ ds, 0 < d ∧ d ≤ 32768

theorem filled (good : Legal ds) (w : Nat) : Valid w ds.reverse (build w ds) := by
  have aux {zs : List Nat} {q : Bank} (prior : Valid w zs q) :
      Valid w (ds.reverse++zs) (ds.foldl (put w) q) := by
    induction ds generalizing zs q with
    | nil => exact prior
    | cons d ds ih =>
      have ⟨pos,next⟩ := List.forall_mem_cons.mp good
      rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.foldl_cons]
      exact ih next (update prior pos.1 pos.2)
  have yes := aux (start w)
  rwa [List.append_nil] at yes

theorem sound (good : Legal ds) (w : Nat) : select w ds ⊆ ds := by
  intro d hit
  obtain ⟨someD,mem,eq⟩ := List.mem_filterMap.mp hit
  change someD = some d at eq
  subst someD
  obtain ⟨i,atI⟩ := List.mem_iff_getElem?.mp mem
  rw [Array.getElem?_toList] at atI
  exact List.mem_reverse.mp ((filled good w).inside i d atI).1

theorem covers (good : Legal ds) (w : Nat) (d : Nat) (hit : d ∈ ds) :
    ∃ e ∈ select w ds, Covers w e d := by
  obtain ⟨e,atI,h⟩ := (filled good w).complete d (List.mem_reverse.mpr hit)
  exact ⟨e,List.mem_filterMap.mpr ⟨some e,List.mem_iff_getElem?.mpr
    ⟨_,by rw [Array.getElem?_toList];exact atI⟩,rfl⟩,h⟩

theorem bound (good : Legal ds) (w : Nat) : (select w ds).length ≤ farKey w+1 := by
  have low := List.length_filterMap_le (id : Option Nat → Option Nat) (build w ds).toList
  exact Nat.le_trans low (Nat.le_of_eq (filled good w).size)

end RCompress.Deflate.JointFixed.Buckets
