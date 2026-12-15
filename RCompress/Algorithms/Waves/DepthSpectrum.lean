import RCompress.Algorithms.Waves.StageSpectrum

namespace RCompress.LZ.Wave.Peak
open Profile

def top (r n : Nat) := min r (roundsFor n 1)
def point (n k : Nat) : Price := (rounds (2^k) n,k)
def spectrum (r n : Nat) := (List.range (top r n+1)).map (point n)

theorem stages_iff (ts : List Task) (k : Nat) :
    (depth.score ts).2 ≤ k ↔ ∀ t ∈ ts, t.mode.stages ≤ k := by
  obtain ⟨ys,rfl⟩ : ∃ ys : List Task, ts = ys.reverse :=
    ⟨ts.reverse,(List.reverse_reverse ts).symm⟩
  induction ys with
  | nil => simp [Metric.score,depth,pair]
  | cons a ys ih =>
    rcases a with ⟨m,n⟩
    rw [List.reverse_cons,Metric.next,List.forall_mem_append,List.forall_mem_singleton]
    exact (Nat.max_le (a := (depth.score ys.reverse).2) (b := m.stages)).trans
      (and_congr_left' ih)

variable {r k n s : Nat} {xs : List Op} {ts : List Task} {p : Price}

theorem limit (ok : Schedule (menu r) xs ts) (chain : ∀ x ∈ xs, x = Op.back 1)
    (cost : ∀ t ∈ ts, t.mode.stages ≤ k) :
    xs.length ≤ ts.length * 2^k := by
  induction ok with
  | nil => exact Nat.zero_le _
  | @issue a b m rest _ valid _ ih =>
    obtain ⟨front,after⟩ := List.forall_mem_append.mp chain
    obtain ⟨first,later⟩ := List.forall_mem_cons.mp cost
    have part := ih after later
    have eq : a = List.replicate a.length (Op.back 1) := List.eq_replicate_iff.mpr ⟨rfl,front⟩
    have width := valid.2.2
    rw [eq,uniform,Nat.mul_one] at width
    have h := Nat.le_trans width (Nat.pow_le_pow_right (by decide) first)
    rw [List.length_append,List.length_cons,Nat.succ_mul]
    omega

theorem bound (ok : depth.Attained (menu r) (run n) p) :
    rounds (2^p.2) n ≤ p.1 := by
  obtain ⟨ts,h,rfl⟩ := ok
  have eq : (depth.score ts).1 = ts.length := issues true ts
  rw [eq,rounds_le (Nat.pow_pos (by decide))]
  have le := limit h (fun _ mem => List.eq_of_mem_replicate mem)
    ((stages_iff _ _).mp (Nat.le_refl _))
  rwa [run,List.length_replicate] at le

theorem strict (lt : s < k) (last : k ≤ top r n) :
    rounds (2^k) n < rounds (2^s) n := by
  have need : ¬ n ≤ 2^s := by
    intro bad
    have low : roundsFor n 1 ≤ s := (stages (by decide) ..).mpr (by simpa)
    unfold top at last;omega
  let q := rounds (2^s) n
  have pos : 0 < 2^s := Nat.pow_pos (by decide)
  have fits : n ≤ q*2^s := LZ.capacity pos _
  have large : 2 ≤ q := by
    by_cases small : q ≤ 1
    · have := Nat.mul_le_mul_right (2^s) small
      rw [Nat.one_mul] at this;omega
    · omega
  have grow : 2^s*2 ≤ 2^k := by
    rw [← Nat.pow_succ];exact Nat.pow_le_pow_right (by decide) lt
  have wide : n ≤ (q-1)*2^k := by
    apply Nat.le_trans _ (Nat.mul_le_mul_left (q-1) grow)
    rw [Nat.mul_comm (2^s),← Nat.mul_assoc]
    exact Nat.le_trans fits (Nat.mul_le_mul_right _ (by omega))
  have h := (rounds_le (Nat.pow_pos (by decide : 0 < 2) : 0 < 2^k)).mpr wide
  change _ < q
  omega

end RCompress.LZ.Wave.Peak

namespace RCompress.LZ.Wave.Peak
open Profile

def use (r k : Nat) (ns : List Nat) := ns.map fun i => Task.mk ⟨2^r,k⟩ i

variable {r n k : Nat} {xs : List Op} {h v : Bytes}

theorem withDepth (inside : k ≤ r) (run : execute h xs = some v)
    {ns : List Nat} (sizes : Plan (2^k) xs.length ns) :
    Schedule (menu r) xs (use r k ns) := by
  induction ns generalizing h xs v with
  | nil =>
    obtain rfl := List.eq_nil_of_length_eq_zero sizes.1.symm
    exact .nil
  | cons a ns ih =>
    obtain ⟨length,valid⟩ := sizes
    obtain ⟨⟨pos,short⟩,more⟩ := List.forall_mem_cons.mp valid
    rw [List.sum_cons] at length
    obtain ⟨u,y,first,last,_⟩ := tail run a
    have rest := ih last ⟨by rw [List.length_drop];omega,more⟩
    have le : (xs.take a).length = a := by rw [List.length_take];omega
    have legal : Allows ⟨2^r,k⟩ (xs.take a) :=
      ⟨by omega,Nat.le_trans (by rw [le];exact short) (Nat.pow_le_pow_right (by decide) inside),
        (finished first k).mp (full first (by omega))⟩
    have plan := Schedule.issue (options.mpr ⟨rfl,inside⟩) legal rest
    rw [List.take_append_drop,le] at plan
    exact plan

theorem price (r k : Nat) (ns : List Nat) (some : ns ≠ []) :
    depth.score (use r k ns) = (ns.length,k) := by
  apply Prod.ext
  · rw [show (depth.score (use r k ns)).1 = (use r k ns).length from issues true _,use,
      List.length_map]
  · change (depth.score (use r k ns)).2 = k
    apply Nat.le_antisymm
    · rw [stages_iff]
      intro t mem
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
      exact Nat.le_refl _
    · have all := (stages_iff (use r k ns) _).mp (Nat.le_refl _)
      cases ns with
      | nil => contradiction
      | cons a as => exact all ⟨⟨2^r,k⟩,a⟩ List.mem_cons_self

theorem ordinary (ok : execute h xs = some v) (useful : k ≤ top r xs.length) :
    depth.Attained (menu r) xs (point xs.length k) := by
  by_cases empty : xs = []
  · subst xs
    have eq : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans useful (Nat.min_le_right ..))
    subst k
    exact ⟨[],.nil,rfl⟩
  · have pos : 0 < 2^k := Nat.pow_pos (by decide)
    have spec := schedule_valid pos xs.length
    have live : schedule (2^k) xs.length ≠ [] := by
      intro eq
      have len := spec.1
      rw [eq,List.sum_nil] at len
      exact empty (List.eq_nil_of_length_eq_zero len.symm)
    refine ⟨_,withDepth (Nat.le_trans useful (Nat.min_le_left ..)) ok spec,?_⟩
    rw [price _ _ _ live,schedule_length pos];rfl

end RCompress.LZ.Wave.Peak

namespace RCompress.LZ.Wave.Peak
open Profile

variable {r n k : Nat} {xs : List Op} {h v : Bytes} {p : Price}

theorem limited (ok : execute h xs = some v) (best : depth.Efficient (menu r) xs p) :
    p.2 ≤ top r xs.length := by
  obtain ⟨ts,valid,rfl⟩ := best.1
  have depthBound := Profile.depthBound valid
  by_cases below : r ≤ roundsFor xs.length 1
  · rw [top,Nat.min_eq_left below];exact depthBound
  · have take := ordinary ok (Nat.le_refl (top r xs.length))
    have width : xs.length ≤ 2^(top r xs.length) := by
      rw [top,Nat.min_eq_right (by omega : roundsFor xs.length 1 ≤ r)]
      have h := (stages (Nat.le_refl 1) xs.length (roundsFor xs.length 1)).mp (Nat.le_refl _)
      rwa [Nat.mul_one] at h
    have count : rounds (2^(top r xs.length)) xs.length ≤ ts.length := by
      by_cases empty : ts = []
      · subst ts
        have le := valid.count.1
        rw [← le];exact Nat.zero_le _
      · have pos := List.length_pos_iff.mpr empty
        rw [rounds_le (Nat.pow_pos (by decide))]
        exact Nat.le_trans width (Nat.le_mul_of_pos_left _ pos)
    by_cases le : (depth.score ts).2 ≤ top r xs.length
    · exact le
    · have eq := best.2 _ take
        ⟨Nat.le_trans count (Nat.le_of_eq (issues true ts).symm),Nat.le_of_not_ge le⟩
      exact Nat.le_of_eq (congrArg Prod.snd eq.symm)

theorem attained (le : k ≤ top r n) : depth.Attained (menu r) (run n) (point n k) := by
  have h := ordinary (r := r) (k := k)
    (copied n (h := [0]) (d := 1) (by decide) (by decide))
    (by rw [List.length_replicate];exact le)
  rwa [List.length_replicate] at h

theorem optimal (le : k ≤ top r n) : depth.Efficient (menu r) (run n) (point n k) := by
  refine ⟨attained le,?_⟩
  intro p ok below
  have floor := bound ok
  change p.1 ≤ rounds (2^k) n ∧ p.2 ≤ k at below
  by_cases same : p.2 = k
  · rw [same] at floor
    exact Prod.ext (Nat.le_antisymm below.1 floor) same
  · have := strict (s := p.2) (by omega) le;omega

theorem exact : p ∈ profile depth r (run n) ↔ p ∈ spectrum r n := by
  rw [profile,depth.optimal,spectrum,List.mem_map]
  constructor
  · intro ok
    have h := limited (copied n (h := [0]) (d := 1) (by decide) (by decide)) ok
    rw [List.length_replicate] at h
    exact ⟨p.2,List.mem_range.mpr (Nat.lt_succ_of_le h),
      ok.2 _ (attained h) ⟨bound ok.1,Nat.le_refl _⟩⟩
  · rintro ⟨k,mem,rfl⟩
    exact optimal (Nat.le_of_lt_succ (List.mem_range.mp mem))

theorem capacity (ok : execute h xs = some v) (r : Nat) :
    (profile depth r xs).length ≤ top r xs.length+1 :=
  Profile.count (peak := true) (fun _ hit => limited ok (depth.optimal.mp hit))

theorem sharp (r n : Nat) :
    (profile depth r (run n)).length = top r n+1 := by
  have bound := capacity (copied n (h := [0]) (d := 1) (by decide) (by decide)) r
  rw [List.length_replicate] at bound
  refine Nat.le_antisymm bound ?_
  have sub : List.range (top r n+1) ⊆ (profile depth r (run n)).map Prod.snd := by
    intro s mem
    exact List.mem_map.mpr ⟨point n s,depth.optimal.mpr
      (optimal (Nat.le_of_lt_succ (List.mem_range.mp mem))),rfl⟩
  have le := List.nodup_range.length_le_of_subset sub
  rwa [List.length_range,List.length_map] at le

end RCompress.LZ.Wave.Peak
