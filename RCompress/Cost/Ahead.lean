import RCompress.Algorithms.GreedyRefill

namespace RCompress.Wire.Machine

variable {σ α : Type} {m : Machine σ α} {c : Cursor σ} {xs ys : Bytes} {out : List α}

theorem suffix_bytes (ok : m.Ready c) (done : m.reference c xs = .done out ys) :
    ys.length < xs.length := by
  rw [reference,finish] at done
  split at done
  next halt =>
    cases done
    have lt := suffix ok halt
    obtain ⟨pad,_,eq⟩ := byteTail_spec (m.drain c.state (c.pending++unpack xs)).rest
    have len := congrArg List.length eq
    rw [List.length_append,unpack_length] at len
    rw [unpack_length] at lt
    omega
  next => split at done <;> contradiction

namespace Refill.Problem

variable {p : Problem σ α} {q j : Nat}

theorem Path.inside (h : p.Path q j) : j ≤ p.input.length := by
  cases h with
  | origin => exact Nat.zero_le _
  | more _ hop => exact hop.within

theorem Path.no_skip (h : p.Path q j) : q ≤ j ∧ j ≤ q * max 1 p.limit := by
  induction h with
  | origin => simp
  | more _ hop ih =>
    have := hop.advances
    have := hop.cap
    rw [Nat.succ_mul];omega

theorem earlier_than (done : p.reader.reference p.start p.input = .done out ys)
    (live : p.active j) : j < p.input.length - ys.length := by
  have eq := p.reader.divided p.start j p.input
  rw [done] at eq
  have waiting := live.2
  unfold result at waiting
  cases first : p.reader.reference p.start (p.input.take j) with
  | bad | done => rw [first] at waiting;contradiction
  | more tokens next =>
    rw [first,Result.follow] at eq
    have ok := Machine.waiting first
    cases after : p.reader.reference next (p.input.drop j) with
    | bad | more => rw [after] at eq;contradiction
    | done stream tail =>
      rw [after,Result.add] at eq
      cases eq
      have lt := suffix_bytes ok after
      rw [List.length_drop] at lt;omega

theorem no_shorter (done : p.reader.reference p.start p.input = .done out ys)
    (endAt : j ≤ p.input.length) (stop : ¬p.active j) :
    p.input.length - ys.length ≤ j := by
  by_cases enough : j = p.input.length
  · omega
  have eq := p.reader.divided p.start j p.input
  rw [done] at eq
  cases first : p.reader.reference p.start (p.input.take j) with
  | bad => rw [first] at eq;contradiction
  | more out next =>
    exact False.elim (stop ⟨by omega,by rw [result,first];rfl⟩)
  | done stream tail =>
    rw [first,Result.follow] at eq
    cases eq
    rw [List.length_append,List.length_drop];omega

theorem Stop.ahead (endAt : p.Stop q) (done : p.reader.reference p.start p.input = .done out ys)
    (ready : p.reader.Ready p.start) :
    let used := p.input.length - ys.length
    used ≤ p.reach q ∧ p.reach q < used + min 8 (max 1 p.limit) := by
  have le := no_shorter done endAt.path.inside endAt.arrived
  refine ⟨le,?_⟩
  have pos := suffix_bytes ready done
  cases q with
  | zero => rw [reach] at le;omega
  | succ q =>
    have early := earlier_than done (endAt.earlier q (by omega))
    rw [reach,front];unfold room;omega

theorem byte_count (ok : p.Stop q) (done : p.reader.reference p.start p.input = .done out ys)
    (ready : p.reader.Ready p.start) (byte : p.limit = 1) :
    q = p.input.length-ys.length := by
  have bound := ok.ahead done ready
  have path := ok.path.no_skip
  simp only [byte,Nat.max_self,Nat.mul_one] at path bound
  omega

end Refill.Problem
end RCompress.Wire.Machine
