import RCompress.Formats.Brotli.Segmentation.SnapshotPath

namespace RCompress.Brotli.Segment

namespace Tile
open Lane

namespace Bank

structure Frontier where
  next : Nat
  best : Nat
  kept : List (Nat × Bill)

def observe (st : Frontier) (b : Bill) : Frontier :=
  ⟨st.next+1,min st.best b.work,
   if b.work < st.best then (st.next,b)::st.kept else st.kept⟩

def scan (f : Nat → Bill) (bound k : Nat) :=
  ((List.range k).map f).foldl observe ⟨0,bound,[]⟩

theorem scanned (f : Nat → Bill) (bound k : Nat) :
    let st := scan f bound k
    st.next = k ∧
    (∀ x, x < st.best ↔ x < bound ∧ ∀ j, j < k → x < (f j).work) ∧
    (∀ i b, (i,b) ∈ st.kept ↔ i < k ∧ b = f i ∧ b.work < bound ∧
       ∀ j, j < i → b.work < (f j).work) := by
  induction k with
  | zero => simp [scan]
  | succ k ih =>
    obtain ⟨next,small,kept⟩ := ih
    have step : scan f bound (k+1) = observe (scan f bound k) (f k) := by
      simp [scan,List.range_succ]
    simp only [step,observe,next,Nat.lt_min,small,true_and]
    constructor
    · intro x
      constructor
      · rintro ⟨⟨h,g⟩,t⟩
        exact ⟨h,fun j u => if e : j=k then by rwa [e] else g j (by omega)⟩
      · rintro ⟨h,g⟩
        exact ⟨⟨h,fun j v => g j (by omega)⟩,g k (by omega)⟩
    · intro i b
      split
      next keep =>
        rw [List.mem_cons,kept,Prod.mk.injEq]
        constructor
        · rintro (⟨rfl,rfl⟩|⟨lt,a⟩)
          · exact ⟨by omega,rfl,keep⟩
          · exact ⟨by omega,a⟩
        · rintro ⟨lt,rfl,a⟩
          by_cases h : i=k
          · exact .inl ⟨h,congrArg f h⟩
          · exact .inr ⟨by omega,rfl,a⟩
      next discard =>
        rw [kept]
        constructor
        · rintro ⟨lt,a⟩;exact ⟨by omega,a⟩
        · rintro ⟨lt,rfl,a⟩
          have ne : i ≠ k := fun eq => discard (eq ▸ a)
          exact ⟨by omega,rfl,a⟩

def front (w : WordList) (qs : List Request) (cap : Nat) :=
  let rows := sweep w qs cap
  (rows.toList.foldl observe ⟨0,qs.length+1,[]⟩).kept.reverse

theorem front_iff (w : WordList) (qs : List Request) (cap i : Nat) (b : Bill) :
    (i,b) ∈ front w qs cap ↔ i ≤ cap ∧ b = price w i qs ∧ Efficient w qs i ∧
      ∀ j, j < i → price w j qs ≠ price w i qs := by
  let f := fun i => price w i qs
  rw [front,sweepEq,List.mem_reverse]
  change (i,b) ∈ (scan f (qs.length+1) (cap+1)).kept ↔ _
  rw [(scanned f _ _).2.2,record]
  constructor
  · rintro ⟨lt,rfl,_,h⟩
    refine ⟨by omega,rfl,fun j hj => .inr (h j hj),?_⟩
    intro j hj same
    have bad := h j hj
    change f j = f i at same
    rw [same] at bad
    exact Nat.lt_irrefl _ bad
  · rintro ⟨le,rfl,best,fresh⟩
    have strict : ∀ j, j < i → (f i).work < (f j).work := fun j h =>
      (best j h).resolve_left (fresh j h)
    refine ⟨by omega,rfl,?_,strict⟩
    have base : (f 0).work = qs.length := by simp [f,zero,Bill.work]
    cases i with
    | zero => unfold f at base;omega
    | succ i => have := strict 0 (by omega);unfold f at this base;omega

theorem firstLimit (f : Nat → Bill) (i : Nat) :
    ∃ j, j ≤ i ∧ f j = f i ∧ ∀ k, k < j → f k ≠ f j := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases prior : ∃ j, j < i ∧ f j = f i
    · obtain ⟨j,lt,same⟩ := prior
      obtain ⟨k,le,eq,earliest⟩ := ih j lt
      exact ⟨k,by omega,eq.trans same,earliest⟩
    · exact ⟨i,Nat.le_refl _,rfl,fun j lt eq => prior ⟨j,lt,eq⟩⟩

/-- The frontier at a covering limit represents every efficient bill,
    including limits beyond the largest row. -/
theorem complete {w : WordList} {cap : Nat} (covers : Covers w cap)
    (qs : List Request) (b : Bill) :
    (∃ i, (i,b) ∈ front w qs cap) ↔ ∃ i, b = price w i qs ∧ Efficient w qs i := by
  constructor
  · rintro ⟨i,hit⟩
    obtain ⟨_,h,ok,_⟩ := (front_iff ..).mp hit
    exact ⟨i,h,ok⟩
  · rintro ⟨i,rfl,ok⟩
    obtain ⟨j,_,same,earliest⟩ := firstLimit (fun c => price w c qs) i
    refine ⟨j,(front_iff ..).mpr ⟨?_,same.symm,?_,earliest⟩⟩
    · exact Nat.le_of_not_gt (fun h => earliest cap h (saturated covers (Nat.le_of_lt h) qs))
    · intro k win
      exact ok k (by rw [← same];exact win)

end Bank

end Tile

end RCompress.Brotli.Segment
