import RCompress.Pipeline.Transport

namespace RCompress.LZ.Flow
open Wire

variable {σ : Type}

structure Live (m : Machine σ Token) (p : Limits) (s : Port σ Ring) (h : Bytes) : Prop where
  ready : m.Ready s.mark.cursor
  valid : s.mark.held.Valid
  prior : s.history.Holds p.window h

def compose (f : Port σ Ring → Bytes → Reply σ Ring) (ys : Bytes) :
    Reply σ Ring → Reply σ Ring
  | .error why => .error why
  | .done out left tail => .done out left (tail++ys)
  | .more out next => (f next ys).prepend out

variable {m : Machine σ Token} {p : Limits} {s z : Port σ Ring} {h xs ys out : Bytes}
  {e : Tape.Engine} {width : Nat}

theorem begin {c : Machine.Cursor σ} (ready : m.Ready c) (p : Limits) (h : Bytes) (left : Nat) :
    Live m p (start c p h left) h :=
  ⟨by rw [start];dsimp only;rw [store_eq];exact ready,Reservoir.ofBits_valid _,Ring.restored ..⟩

theorem Live.tape (ok : Live m p s h) : s.context.tape.Holds p.window h :=
  ⟨h,ok.prior,by simp [Port.context]⟩

theorem stored (ok : Live m p s h) (e : Tape.Engine) (width : Nat) (xs : Bytes) :
    packet m e p width s xs = close (ideal m e p s.context xs) :=
  congrArg close (execute_eq m e p width _ xs ok.ready)

theorem change_engine (ok : Live m p s h) (e f : Tape.Engine) (xs : Bytes) :
    ideal m e p s.context xs = ideal m f p s.context xs := by
  simp only [ideal,applyBatch,Tape.run_eq ok.tape]

theorem preserve (ok : Live m p s h) {next : Context σ}
    (hit : ideal m e p s.context xs = .more next) :
    Live m p next.save (h++next.tape.out.toList) ∧ next.left+next.tape.out.size = s.left ∧
    next.tape.out.size ≤ 8*xs.length*max 1 p.maxLength := by
  obtain ⟨ready,ts,token,run⟩ := waiting hit
  have cost := Machine.new_steps ok.ready (unpack xs)
  have bound := (m.accounting s.mark.cursor.state (s.mark.cursor.pending ++ unpack xs)).1
  have le : ts.length ≤ 8*xs.length := by
    rw [Machine.reference,Machine.finish] at token
    split at token
    · contradiction
    split at token
    · injection token with eq _
      subst ts
      rw [unpack_length] at cost
      exact Nat.le_trans bound cost
    · contradiction
  obtain ⟨a,legal,lim,eq,used⟩ := (Tape.run_iff ok.tape).mp run
  have same : next.tape.out.toList = a := by rw [eq,Tape.out_append];rfl
  have len : next.tape.out.size = a.length := by simpa using congrArg List.length same
  rw [same,len]
  have credit : next.left+a.length = s.left := by
    change next.left = s.left - a.length at used
    change a.length ≤ s.left at lim
    omega
  refine ⟨⟨?_,?_,?_⟩,credit,Nat.le_trans legal.bound (Nat.mul_le_mul_right _ le)⟩
  · simp only [Context.save,store_eq];exact ready
  · exact Reservoir.ofBits_valid _
  · change next.tape.release.base.Holds _ _
    rw [eq]
    have ring := ok.prior.commit (s.context.tape.append a).out
    rw [Tape.out_append] at ring
    exact ring

theorem next_live (ok : Live m p s h) (hit : packet m e p width s xs = .more out z) :
    Live m p z (h++out) ∧ z.left+out.length = s.left ∧ out.length ≤ 8*xs.length*max 1 p.maxLength := by
  rw [stored ok] at hit
  cases result : ideal m e p s.context xs with
  | more next =>
    rw [result,close] at hit;cases hit
    rw [Array.length_toList]
    exact preserve ok result
  | _ => rw [result] at hit;contradiction

theorem observe_prepend (r : Reply σ Ring) (out : Bytes) :
    (r.prepend out).observe = r.observe.prepend out := by cases r <;> rfl

theorem two (ok : Live m p s h) (e f : Tape.Engine) (u v : Nat) (xs ys : Bytes) :
    (packet m e p u s (xs++ys)).observe =
      (compose (packet m f p v) ys (packet m e p u s xs)).observe := by
  rw [stored ok,stored ok,ideal_append]
  cases got : ideal m e p s.context xs with
  | error => rfl
  | done => rfl
  | more next =>
    have good := (preserve ok got).1
    rw [follow,close,compose,observe_prepend,stored good]
    obtain ⟨_,_,_,run⟩ := waiting got
    obtain ⟨a,_,_,eq,_⟩ := (Tape.run_iff ok.tape).mp run
    have ready : next.tape.Holds p.window (h++a) := by rw [eq];exact ok.tape.append _
    exact reset m p next _ ready e f ys

end RCompress.LZ.Flow
