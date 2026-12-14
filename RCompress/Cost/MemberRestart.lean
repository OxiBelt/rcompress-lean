import RCompress.Formats.Deflate.MemberScan

namespace RCompress.Deflate.Collect

/-- Control experiment. Reconstruct the whole remaining bit list per
    member and charge one unit per explicit source-byte expansion.
    The second result counts the input volumes of these unpack calls. -/
def restart (budget : Nat) : Nat → Nat → Bytes → List Entry → Option (List Entry × Nat)
  | 0,_,bs,acc => if bs = [] then some (acc.reverse,0) else none
  | fuel+1,k,bs,acc => do
    if bs = [] then return (acc.reverse,0)
    let (f,next) ← member budget k (begin bs)
    let (out,cost) ← restart budget fuel (k-f.info.length) next.bytes (f::acc)
    return (out,bs.length+cost)

def baseline (k : Nat) (bs : Bytes) :=
  if bs = [] then none else restart (8*bs.length) (bs.length/20) k bs []

variable {budget fuel k : Nat} {bs : Bytes} {acc out : List Entry} {amount : Nat}

theorem restart_eq (limit : 8*bs.length ≤ budget) (fuel k : Nat) (acc : List Entry) :
    (restart budget fuel k bs acc).map Prod.fst = gather budget fuel k (begin bs) acc := by
  induction fuel generalizing bs k acc with
  | zero => cases bs <;> rfl
  | succ fuel ih =>
    rw [restart,gather]
    by_cases empty : bs = []
    · subst bs;rfl
    rw [ite_eq_right empty,ite_eq_right (show (begin bs).bytes ≠ [] from empty)]
    cases h : member budget k (begin bs) with
    | none => rfl
    | some pair =>
      obtain ⟨f,c⟩ := pair
      obtain ⟨sync,⟨head,_,eq⟩,_⟩ := (member_iff limit).mp h
      have room : 8*c.bytes.length ≤ budget := by rw [eq,List.length_append] at limit;omega
      simp only [Option.bind_eq_bind,Option.bind_some]
      have next := ih room (k-f.info.length) (f::acc)
      rw [← show gather budget fuel (k-f.info.length) c (f::acc) =
        gather budget fuel (k-f.info.length) (begin c.bytes) (f::acc) from by rw [sync];rfl] at next
      rw [← next]
      cases restart budget fuel (k-f.info.length) c.bytes (f::acc) <;> rfl

theorem compare (k : Nat) (bs : Bytes) : (baseline k bs).map Prod.fst = file k bs := by
  rw [baseline,file];split
  next => rfl
  next => exact restart_eq (Nat.le_refl _) _ _ _

theorem range (limit : 8*bs.length ≤ budget)
    (hit : restart budget fuel k bs acc = some (out,amount)) :
    ∃ n, out.length = acc.length+n ∧ 20*n ≤ bs.length ∧
      bs.length+10*n*(n-1) ≤ amount ∧ amount+10*n*(n-1) ≤ n*bs.length := by
  induction fuel generalizing bs k acc amount with
  | zero =>
    rw [restart] at hit;split at hit
    next e => subst bs;cases hit;exact ⟨0,by simp⟩
    next => contradiction
  | succ fuel ih =>
    rw [restart] at hit;split at hit
    next e => subst bs;cases hit;exact ⟨0,by simp⟩
    next =>
      obtain ⟨⟨f,c⟩,first,rest⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨⟨ys,fee⟩,recStep,done⟩ := Option.bind_eq_some_iff.mp rest
      cases done
      obtain ⟨_,⟨head,ok,eq⟩,x,legal,_⟩ := (member_iff limit).mp first
      have start : Verified f x (head.bytes++f.raw++Inspect.trailer f.info) :=
        ⟨legal,head,ok,rfl⟩
      have gap : c.bytes.length+20 ≤ bs.length := by
        have := start.size;have := start.payload.lower
        rw [eq,List.length_append];omega
      obtain ⟨n,count,size,low,high⟩ := ih (by omega : 8*c.bytes.length ≤ budget) recStep
      have big := Nat.mul_le_mul_left n gap
      rw [Nat.mul_add] at big
      rw [List.length_cons] at count
      have shape : 10*(n+1)*n = 10*n*(n-1)+20*n := by
        cases n with
        | zero => decide
        | succ n =>
          rw [Nat.add_sub_cancel]
          simp only [Nat.mul_succ,Nat.add_mul];omega
      refine ⟨n+1,by omega,by omega,?_,?_⟩
      · rw [Nat.add_sub_cancel,shape];omega
      · rw [Nat.add_sub_cancel,shape,Nat.succ_mul n bs.length];omega

end RCompress.Deflate.Collect
