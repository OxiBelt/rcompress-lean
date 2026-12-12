import RCompress.Pipeline.HighwayAhead

namespace RCompress.Highway.Ahead

def charged (s : Ahead) : Bytes → Nat
  | [] => 0
  | b::xs =>
    let t := step s b
    t.2 + charged t.1 xs

theorem exact_work {s : Stream} {n : Nat} (len : s.tail.length = n%32) (xs : Bytes) :
    n/16 + charged (stage s) xs = (n+xs.length)/16 := by
  induction xs generalizing s n with
  | nil => simp [charged]
  | cons b bs ih =>
    have short : s.tail.length < 32 := by omega
    have next : (Highway.feed s [b]).tail.length = (n+1)%32 := by
      have h := (Packets.consume_spec 32 absorb (by decide) s.state (s.tail ++ [b])).residual.2
      rw [List.length_append,List.length_singleton,len,Nat.mod_add_mod] at h
      exact h.symm
    have later := ih next
    rw [charged,List.length_cons]
    obtain ⟨result,cost⟩ := single short b
    rw [result,cost]
    split <;> omega

theorem half_steps (key : Lanes) (xs : Bytes) : charged (start key) xs = xs.length/16 := by
  have h : (Highway.start key).tail.length = 0%32 := rfl
  simpa only [start,Nat.zero_add,Nat.zero_div] using exact_work h xs

theorem discarded (key : Lanes) (xs : Bytes) :
    charged (start key) xs = 2*(xs.length/32) + if xs.length%32 < 16 then 0 else 1 := by
  rw [half_steps]
  split <;> omega

theorem buffer (key : Lanes) (xs : Bytes) :
    let active := feed (start key) xs
    active.committed.tail.length ≤ 31 ∧
      (active.pending.isSome = true ↔ 16 ≤ xs.length%32) := by
  have short : (Highway.start key).tail.length < 32 := by change 0 < 32;decide
  have size := (normal key xs).residual.2
  simp only [start,refinement short]
  simp only [stage]
  split
  · simp only [Option.isSome_some,true_iff]
    omega
  · simp only [Option.isSome_none,Bool.false_eq_true,false_iff]
    omega

/-- Additive one-worker latency model. A complete packet becomes
    available in two stages separated by slack. Both halves compete
    for one worker. The last partial packet can waste one half. -/
def waitCost (n half : Nat) := 2*(n/32)*half
def speculativeCost (n half slack : Nat) :=
  (n/32)*(half+(half-slack)) + (if n%32 < 16 then 0 else half)

theorem tradeoff (n half slack : Nat) :
    speculativeCost n half slack + n/32*min half slack =
      waitCost n half + (if n%32 < 16 then 0 else half) := by
  have identity : half + (half-slack) + min half slack = half + half := by omega
  have eq := congrArg (fun a => n/32*a) identity
  rw [Nat.mul_add,Nat.mul_add, Nat.mul_add] at eq
  simp only [speculativeCost,waitCost,Nat.mul_add,Nat.add_mul,Nat.two_mul]
  omega

theorem improved (n half slack : Nat) :
    speculativeCost n half slack < waitCost n half ↔
    (if n%32 < 16 then 0 else half) < n/32*min half slack := by
  have := tradeoff n half slack
  omega

end RCompress.Highway.Ahead
