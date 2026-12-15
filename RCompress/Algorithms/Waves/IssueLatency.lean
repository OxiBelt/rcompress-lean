import RCompress.Algorithms.Waves.IssuePrefix

namespace RCompress.LZ.Wave.Rebase.Buffer

def lag : List Task → Nat
  | [] => 0
  | t::ts => max (t.lanes-1) (lag ts)

theorem limit (ts : List Task) (i : Nat) : waiting ts i ≤ lag ts := by
  induction ts generalizing i with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    rw [lag,waiting]
    split
    · omega
    · exact Nat.le_trans (ih _) (Nat.le_max_right ..)

theorem peak (ts : List Task) :
    ∃ i, i ≤ (ts.map Task.lanes).sum ∧ waiting ts i = lag ts := by
  induction ts with
  | nil => exact ⟨0,Nat.le_refl _,rfl⟩
  | cons t ts ih =>
    obtain ⟨i,room,eq⟩ := ih
    rw [lag,List.map_cons,List.sum_cons]
    by_cases later : t.lanes-1 ≤ lag ts
    · exact ⟨t.lanes+i,by omega,by
        rw [waiting,ite_eq_right (by omega),Nat.add_sub_cancel_left,eq,Nat.max_eq_right later]⟩
    · exact ⟨t.lanes-1,by omega,by rw [waiting,ite_eq_left (by omega)];omega⟩

theorem bound {b : Nat} {ts : List Task} : lag ts ≤ b ↔ ∀ t ∈ ts, t.lanes ≤ b+1 := by
  induction ts with
  | nil => simp [lag]
  | cons t ts ih =>
    rw [lag,Nat.max_le,ih,List.forall_mem_cons]
    exact and_congr_left fun _ => by omega

def count (k : Nat) (_ : UInt8) := k+1

theorem measured (out : Bytes) (start : Nat) : out.foldl count start = start+out.length := by
  induction out generalizing start with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,ih,count,List.length_cons];omega

end RCompress.LZ.Wave.Rebase.Buffer

namespace RCompress.LZ.Wave.Rebase.Buffer

/-- Count actual sink deliveries at every operand prefix. -/
def Meets (menu : List Mode) (cap : Nat) (h : Bytes) (xs : List Op)
    (ts : List Task) (b : Nat) :=
  ∀ i, i ≤ xs.length → ∃ z, (xs.take i).foldl (push count menu cap)
    (some (start cap h ts 0)) = some z ∧ z.sink ≤ i ∧ i ≤ z.sink+b

variable {menu : List Mode} {ts : List Task} {xs : List Op}
    {cap b i : Nat} {h out : Bytes}

theorem observed (live : Schedule menu xs ts) (room : demand xs ≤ cap)
    (run : execute h xs = some out) (fit : i ≤ xs.length) :
    ∃ z, (xs.take i).foldl (push count menu cap) (some (start cap h ts 0)) = some z ∧
      z.sink + waiting ts i = i := by
  obtain ⟨z,eq,_,_,size⟩ := prefixState count 0 live room run fit
  have le := pending ts i
  exact ⟨_,eq,by rw [size,measured,List.length_take,Wave.size run];omega⟩

theorem exact (live : Schedule menu xs ts) (room : demand xs ≤ cap)
    (run : execute h xs = some out) : Meets menu cap h xs ts b ↔ lag ts ≤ b := by
  constructor
  · intro yes
    obtain ⟨i,fit,attained⟩ := peak ts
    rw [live.count.1] at fit
    obtain ⟨z,hit,_,le⟩ := yes i fit
    obtain ⟨other,found,count⟩ := observed live room run fit
    rw [hit] at found
    cases found
    omega
  · intro bound i fit
    obtain ⟨z,hit,count⟩ := observed live room run fit
    have := limit ts i
    exact ⟨_,hit,by omega,by omega⟩

theorem tight {w : Nat} (positive : 0 < w) :
    let menu : List Mode := [⟨w,0⟩]
    let xs := List.replicate w (Op.back w)
    let h := List.replicate w (0 : UInt8)
    let ts := [Task.mk ⟨w,0⟩ w]
    Schedule menu xs ts ∧ ∀ b, Meets menu w h xs ts b ↔ w-1 ≤ b := by
  intro menu xs h ts
  have mode : Allows ⟨w,0⟩ xs := by
    unfold xs
    rw [Allows,List.length_replicate,uniform]
    simp [positive]
  have schedule : Schedule menu xs ts := by
    have yes : (Mode.mk w 0) ∈ menu := List.mem_singleton.mpr rfl
    have good := Schedule.issue yes mode Schedule.nil
    rw [List.append_nil,show xs.length = w from List.length_replicate] at good
    exact good
  have room : demand xs ≤ w := by
    rw [demand_iff]
    intro d hit
    exact Nat.le_of_eq (Op.back.inj (List.mem_replicate.mp hit).2)
  have run := copied w positive (h := h) (by simp [h])
  exact ⟨schedule,fun b => by rw [exact schedule room run];simp [ts,lag]⟩

end RCompress.LZ.Wave.Rebase.Buffer
