import RCompress.Formats.Deflate.Learned.SkylineCache

namespace RCompress.Deflate.Learned.Skyline.Schedule
open LZ Wave Wave.Joint RCompress.Deflate.Dynamic
open JointFixed.Calendar (Table)

structure Frame where
  store : Cache
  tokens : List Token
  deriving Repr, BEq

def lazyRun (b : Books) (w top : Nat) (q : Table) (m : Method) : Nat → Frame
  | 0 => ⟨Cache.initial w,[]⟩
  | k+1 =>
    let old := lazyRun b w top q m k
    let n := top-k
    let state := Cache.group b w old.store (JointFixed.Calendar.read q n)
    if present b n then
      let next := Cache.read b w m state
      ⟨next,(next.saved.getD []).map (fun d => Token.copy d n) ++ old.tokens⟩
    else ⟨state,old.tokens⟩

variable (b : Books) (w top : Nat) (q : Table) (m : Method)

theorem consistent (k : Nat) :
    let fast := lazyRun b w top q m k
    let reference := run b w top q m k
    Cache.Ok b w m fast.store ∧ fast.store.bank = reference.bank ∧
      fast.tokens = reference.tokens := by
  induction k with
  | zero => exact ⟨Cache.start ..,rfl,rfl⟩
  | succ k ih =>
    obtain ⟨prior,same,ordered⟩ := ih
    obtain ⟨good,link,_⟩ := Cache.group_ok prior (JointFixed.Calendar.read q (top-k))
    rw [same] at link
    simp only [lazyRun,run,emit]
    split
    next live =>
      obtain ⟨ok,eq,saved,_⟩ := Cache.read_ok good
      simp only [ok,eq,saved,link,ordered,Option.getD_some, and_self]
    next no =>
      simp only [good,link,ordered,List.nil_append,and_self]

end RCompress.Deflate.Learned.Skyline.Schedule
