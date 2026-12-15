import RCompress.Algorithms.Waves.DirectGreedy

namespace RCompress.LZ.Wave.Direct

def account (a : Carry) : List Task → Carry
  | [] => a
  | t::ts => account ⟨a.issued+1,t.lanes⟩ ts

variable {w : Nat} {xs : List Op} {tasks : List Task} {a b : Carry}

theorem invoice (a : Carry) (tasks : List Task) :
    (account a tasks).issued = a.issued+tasks.length := by
  induction tasks generalizing a with
  | nil => rfl
  | cons t ts ih => rw [account,ih,List.length_cons];dsimp only;omega

theorem account_better (le : Better a b) (tasks : List Task) :
    Better (account a tasks) (account b tasks) := by
  induction tasks generalizing a b with
  | nil => exact le
  | cons t ts ih =>
    apply ih
    simp only [Better] at *;omega

theorem smallest (ok : Schedule [mode w] xs tasks) (a : Carry) :
    Better (scan w a xs) (account a tasks) := by
  induction ok generalizing a with
  | nil => exact Better.refl _
  | @issue head rest m step yes live _ ih =>
    obtain rfl := List.mem_singleton.mp yes
    rw [append,account]
    exact (ih (scan w a head)).trans (account_better (one a live) _)

theorem continued (ok : Schedule [mode w] xs tasks) (ys : List Op) :
    count w (xs++ys) ≤ (scan w (account (start w) tasks) ys).issued := by
  rw [count,append]
  exact ((smallest ok _).scan _ _).cost

theorem tie (ok : Schedule [mode w] xs tasks) (eq : tasks.length = count w xs) :
    (scan w (start w) xs).used ≤ (account (start w) tasks).used := by
  have le := smallest ok (start w)
  rw [Better,invoice,show (start w).issued = 0 from rfl,Nat.zero_add] at le
  unfold count at eq
  omega

end RCompress.LZ.Wave.Direct

namespace RCompress.LZ.Wave.Direct

theorem account_append (a : Carry) (ts us : List Task) :
    account a (ts++us) = account (account a ts) us := by
  induction ts generalizing a with
  | nil => rfl
  | cons t ts ih => exact ih _

theorem restore {q : Log} {w : Nat} {xs : List Op} (ok : Open w xs q) :
    account (start w) (finalize w q).reverse = q.state := by
  rcases ok with ⟨rfl,rfl⟩|⟨pre,last,rfl,_,_,eq⟩
  · rfl
  · simp only [finalize,eq,Nat.succ_ne_zero,ite_false,List.reverse_cons,account_append]
    rw [account,account,invoice,List.length_reverse]
    simp only [start,Nat.zero_add]

theorem witness_state {w : Nat} {xs : List Op} (ok : Active w xs) :
    account (start w) (plan w xs) = scan w (start w) xs := by
  have h := restore (extend (xs := []) (q := initial w) (.inl ⟨rfl,rfl⟩) ok)
  rw [recorded] at h
  exact h

theorem replay {w : Nat} {h out : Bytes} {xs : List Op} (wide : 0 < w)
    (run : execute h xs = some out) :
    perform [mode w] h xs (plan w xs) = some out :=
  (optimal (live run wide)).1.execute run

theorem counterexample :
    let xs := List.replicate 3 (Op.byte 7)
    let tasks := [Task.mk (mode 2) 1,Task.mk (mode 2) 2]
    Schedule [mode 2] xs tasks ∧
    tasks.length = count 2 xs ∧
    (scan 2 (account (start 2) tasks) [.byte 7]).issued = 3 ∧
    count 2 (xs++[.byte 7]) = 2 := by
  dsimp only
  rw [← plans]
  decide +kernel

end RCompress.LZ.Wave.Direct
