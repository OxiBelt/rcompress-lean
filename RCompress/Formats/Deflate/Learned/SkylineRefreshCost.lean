import RCompress.Formats.Deflate.Learned.SkylineRefresh

namespace RCompress.Deflate.Learned.Skyline.Schedule
open LZ Wave Wave.Joint RCompress.Deflate.Dynamic
open JointFixed.Calendar (Table)

def hits (b : Books) (top : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => hits b top k + (present b (top-k)).toNat

theorem visits (b : Books) (top k : Nat) : hits b top k ≤ k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [hits]
    cases present b (top-k) <;> simp <;> omega

variable (b : Books) (w top : Nat) (q : Table) (m : Method)

theorem counts (k : Nat) :
    let state := (lazyRun b w top q m k).store
    state.changes ≤ JointFixed.Calendar.updates q top k ∧ state.reads ≤ hits b top k := by
  induction k with
  | zero => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ k ih =>
    have ok := (consistent b w top q m k).1
    obtain ⟨group,_,limit,equal⟩ := Cache.group_ok ok (JointFixed.Calendar.read q (top-k))
    obtain ⟨_,_,_,same,delta⟩ := Cache.read_ok group
    obtain ⟨prev,prior⟩ := ih
    simp only [lazyRun,JointFixed.Calendar.updates,hits]
    cases h : present b (top-k) <;> simp only [Bool.false_eq_true,ite_false,ite_true,
      Bool.toNat_false,Bool.toNat_true,same,equal] <;> omega

theorem emitted_cost (k : Nat) :
    (run b w top q m k).tokens.length ≤ hits b top k * slots w := by
  induction k with
  | zero => rw [hits,Nat.zero_mul];exact Nat.le_refl _
  | succ k ih =>
    rw [advance,List.length_append,hits]
    cases present b (top-k) with
    | false => simpa using ih
    | true =>
      simp only [ite_true,Bool.toNat_true,List.length_map]
      rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]
      exact Nat.add_le_add ih (length_bound ..)

theorem limits (book : Model) (r : Request) (i : Nat) (m : Method) :
    let t := JointFixed.Sweep.top r i
    let ss := JointFixed.Sweep.spans r i
    let a := lazyRun book.books r.width t (JointFixed.Calendar.build t ss) m (t-2)
    a.store.reads ≤ min ss.length (hits book.books t (t-2)) ∧
      a.store.changes ≤ ss.length ∧ a.tokens.length ≤ 256*slots r.width := by
  let t := JointFixed.Sweep.top r i
  let ss := JointFixed.Sweep.spans r i
  let q := JointFixed.Calendar.build t ss
  obtain ⟨ok,_,tokens⟩ := consistent book.books r.width t q m (t-2)
  have credit := ok.credit
  obtain ⟨edits,scans⟩ := counts book.books r.width t q m (t-2)
  have total : JointFixed.Calendar.updates q t (t-2) = ss.length := JointFixed.Sweep.insertions r i
  have cap : t ≤ 258 := JointFixed.Sweep.bounded r i
  have le := visits book.books t (t-2)
  rw [total] at edits
  refine ⟨Nat.le_min.mpr ⟨Nat.le_trans (Nat.le_trans (Nat.le_add_right ..) credit) edits,
    scans⟩,edits,?_⟩
  apply Nat.le_trans (Nat.le_of_eq (congrArg List.length tokens))
  exact Nat.le_trans (emitted_cost ..) (Nat.mul_le_mul_right _ (by omega))

end RCompress.Deflate.Learned.Skyline.Schedule
