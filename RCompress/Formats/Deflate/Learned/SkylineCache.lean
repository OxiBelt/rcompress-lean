import RCompress.Formats.Deflate.Learned.SkylineUpdates

namespace RCompress.Deflate.Learned.Skyline.Schedule
open LZ Wave Wave.Joint RCompress.Deflate.Dynamic

structure Cache where
  bank : Bank.State
  saved : Option (List Nat)
  changes : Nat
  reads : Nat
  deriving Repr, BEq

namespace Cache

def initial (w : Nat) : Cache := ⟨Bank.empty w,some [],0,0⟩

def push (b : Books) (w : Nat) (q : Cache) (d : Nat) : Cache :=
  let i := key b w d
  let next := Bank.write b w q.bank d
  if next[i]? != q.bank[i]? then
    ⟨next,none,q.changes+1,q.reads⟩
  else q

def group (b : Books) (w : Nat) (q : Cache) (ds : List Nat) := ds.foldl (push b w) q

/-- A skipped length does not need a materialized list. -/
def read (b : Books) (w : Nat) (m : Method) (q : Cache) :=
  match q.saved with
  | some _ => q
  | none => { q with saved := some (readout b w q.bank m), reads := q.reads+1 }

structure Ok (b : Books) (w : Nat) (m : Method) (q : Cache) : Prop where
  cache : ∀ xs, q.saved = some xs → xs = readout b w q.bank m
  credit : q.reads + q.saved.isNone.toNat ≤ q.changes

variable {b : Books} {w : Nat} {q : Cache} {m : Method}

theorem start (b : Books) (w : Nat) (m : Method) : Ok b w m (initial w) := by
  refine ⟨?_,Nat.le_refl _⟩
  intro xs h
  change some [] = some xs at h
  obtain rfl := Option.some.inj h
  change [] = readout b w (Bank.build b w []) m
  rw [extract]
  have valid := Bank.collected b w []
  have empty : Bank.partialSet b w [] = [] := List.eq_nil_iff_forall_not_mem.mpr
    (fun _ hit => List.not_mem_nil (valid.2.2.1 hit))
  rw [Skyline.select,empty]
  rfl

theorem bank_push (b : Books) (w : Nat) (q : Cache) (d : Nat) :
    (push b w q d).bank = Bank.write b w q.bank d := by
  change (if Bank.changed b w d q.bank then Cache.mk _ _ _ _ else q).bank = _
  split
  · rfl
  next no => exact ((Bank.stable b w d q.bank).mp (Bool.eq_false_iff.mpr no)).symm

theorem Ok.push_valid (ok : Ok b w m q) (d : Nat) : Ok b w m (push b w q d) := by
  rw [push]
  split
  next =>
    refine ⟨by simp,?_⟩
    have := ok.credit
    simp;omega
  next => exact ok

theorem read_ok (ok : Ok b w m q) :
    Ok b w m (read b w m q) ∧ (read b w m q).bank = q.bank ∧
    (read b w m q).saved = some (readout b w q.bank m) ∧
    (read b w m q).changes = q.changes ∧ (read b w m q).reads ≤ q.reads+1 := by
  rw [read]
  split
  next xs seen =>
    have h := ok.cache xs seen
    exact ⟨ok,rfl,seen.trans (congrArg some h),rfl,Nat.le_succ _⟩
  next empty =>
    have credit := ok.credit
    simp [empty] at credit
    exact ⟨⟨fun _ hit => (Option.some.inj hit).symm,by simp [credit]⟩,rfl,rfl,rfl,Nat.le_refl _⟩

theorem group_ok (ok : Ok b w m q) (ds : List Nat) :
    Ok b w m (group b w q ds) ∧
    (group b w q ds).bank = ds.foldl (Bank.write b w) q.bank ∧
    (group b w q ds).changes ≤ q.changes+ds.length ∧ (group b w q ds).reads = q.reads := by
  induction ds generalizing q with
  | nil => exact ⟨ok,rfl,Nat.le_refl _,rfl⟩
  | cons d ds ih =>
    have ⟨yes,eq,le,reads⟩ := ih (ok.push_valid d)
    rw [group,List.foldl_cons,List.foldl_cons,List.length_cons]
    rw [bank_push] at eq
    change Ok b w m (group b w (push b w q d) ds) ∧ _
    refine ⟨yes,eq,?_,?_⟩
    · apply Nat.le_trans le
      rw [push]
      split <;> simp <;> omega
    · apply Eq.trans reads
      rw [push];split <;> rfl

end Cache
end RCompress.Deflate.Learned.Skyline.Schedule
