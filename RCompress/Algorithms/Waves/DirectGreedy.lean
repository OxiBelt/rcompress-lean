import RCompress.Algorithms.Waves.CarryOrder
import RCompress.Algorithms.Waves.WavePrefix

namespace RCompress.LZ.Wave.Direct

variable {w : Nat} {xs : List Op} {a : Carry} {tasks : List Task}

/-- Any admissible issue suffix can be paid for by at most one
    additional issue, regardless of the incoming occupancy. -/
theorem one (a : Carry) (legal : Allows (mode w) xs) :
    Better (scan w a xs) ⟨a.issued+1,xs.length⟩ := by
  obtain ⟨pos,ok⟩ := exact.mp legal
  cases xs with
  | nil => contradiction
  | cons x xs =>
    have first : Better (put w a x) ⟨a.issued+1,1⟩ := by
      rw [put,offer];split
      · exact .inl (Nat.lt_succ_self _)
      · exact .refl _
    have remaining := first.scan w xs
    have tail : Fits w (Carry.mk (a.issued+1) 1).used xs := ok.2
    rw [fits tail] at remaining
    rw [List.length_cons,Nat.add_comm xs.length 1]
    exact remaining

theorem allowance (ok : Schedule [mode w] xs tasks) (a : Carry) :
    (scan w a xs).issued ≤ a.issued+tasks.length := by
  induction ok generalizing a with
  | nil => exact Nat.le_refl _
  | @issue x y m rest yes legal _ ih =>
    obtain rfl := List.mem_singleton.mp yes
    have here := (one a legal).cost
    have later := ih (scan w a x)
    rw [append,List.length_cons]
    dsimp only at here;omega

theorem lower (ok : Schedule [mode w] xs tasks) : count w xs ≤ tasks.length := by
  have h := allowance ok (start w)
  rw [show (start w).issued = 0 from rfl,Nat.zero_add] at h
  exact h

structure Log where
  state : Carry
  closed : List Task
  deriving Repr, DecidableEq

def initial (w : Nat) : Log := ⟨start w,[]⟩

def finalize (w : Nat) (q : Log) :=
  if q.state.issued = 0 then q.closed else ⟨mode w,q.state.used⟩::q.closed

def record (w : Nat) (q : Log) (x : Op) : Log :=
  ⟨put w q.state x,if q.state.used < capacity w x then q.closed else finalize w q⟩

def plan (w : Nat) (xs : List Op) := (finalize w (xs.foldl (record w) (initial w))).reverse

def Open (w : Nat) (xs : List Op) (q : Log) :=
  (xs = [] ∧ q = initial w) ∨
    ∃ pre last, xs = pre++last ∧ Schedule [mode w] pre q.closed.reverse ∧
      Allows (mode w) last ∧ q.state = ⟨q.closed.length+1,last.length⟩

theorem recorded (w : Nat) (xs : List Op) (q : Log) :
    (xs.foldl (record w) q).state = scan w q.state xs := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih => exact ih (record w q x)

variable {q : Log}

theorem Open.finish (ok : Open w xs q) :
    Schedule [mode w] xs (finalize w q).reverse ∧ (finalize w q).length = q.state.issued := by
  rcases ok with ⟨rfl,rfl⟩|⟨pre,last,rfl,old,allowed,eq⟩
  · exact ⟨.nil,rfl⟩
  · have lastOk := Schedule.issue (List.mem_singleton.mpr rfl) allowed Schedule.nil
    rw [List.append_nil] at lastOk
    simp only [finalize,eq,Nat.succ_ne_zero,ite_false,List.reverse_cons,List.length_cons]
    exact ⟨old.join lastOk,True.intro⟩

end RCompress.LZ.Wave.Direct

namespace RCompress.LZ.Wave.Direct

variable {w : Nat} {xs ys : List Op} {x : Op} {q : Log}

theorem Open.more (ok : Open w xs q) (live : 0 < capacity w x) :
    Open w (xs++[x]) (record w q x) := by
  by_cases extend : q.state.used < capacity w x
  · rcases ok with ⟨rfl,rfl⟩|⟨pre,last,rfl,old,valid,eq⟩
    · exact (Nat.not_lt_of_ge (cap w x) extend).elim
    · have size : last.length < capacity w x := by rw [eq] at extend;exact extend
      have allowed := (exact (xs := last++[x]) (w := w)).mpr
        ⟨by simp, (exact.mp valid).2.append (by rw [Nat.zero_add];exact size)⟩
      right
      refine ⟨pre,last++[x],List.append_assoc ..,?_,allowed,?_⟩
      · simp only [record,ite_eq_left extend];exact old
      · simp only [record,put,offer,eq,List.length_append,List.length_singleton,
          ite_eq_left size]
  · obtain ⟨done,len⟩ := ok.finish
    right
    refine ⟨xs,[x],rfl,?_,exact.mpr ⟨Nat.zero_lt_one,live,True.intro⟩,?_⟩
    · simp only [record,ite_eq_right extend];exact done
    · simp only [record,put,offer,ite_eq_right extend,len,List.length_singleton]

theorem extend (seen : Open w xs q) (ok : Active w ys) :
    Open w (xs++ys) (ys.foldl (record w) q) := by
  induction ys generalizing xs q with
  | nil => rwa [List.append_nil,List.foldl_nil]
  | cons x ys ih =>
    have ⟨first,tail⟩ := List.forall_mem_cons.mp ok
    have later := ih (seen.more first) tail
    rwa [List.append_assoc,List.singleton_append] at later

theorem optimal (ok : Active w xs) :
    Schedule [mode w] xs (plan w xs) ∧ (plan w xs).length = count w xs ∧
    ∀ us, Schedule [mode w] xs us → (plan w xs).length ≤ us.length := by
  have initial : Open w [] (initial w) := .inl ⟨rfl,rfl⟩
  obtain ⟨yes,len⟩ := (extend initial ok).finish
  have cost : (plan w xs).length = count w xs := by
    rw [plan,List.length_reverse,len,recorded];rfl
  exact ⟨yes,cost,fun _ h => Nat.le_trans (Nat.le_of_eq cost) (lower h)⟩

end RCompress.LZ.Wave.Direct
