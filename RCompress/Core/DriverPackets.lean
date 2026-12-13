import RCompress.Core.ByteDriver

namespace RCompress.Wire.Driver
variable {S σ : Type}

/-- Tail-recursive packet processing. Empty chunks need no append. -/
def loop (p : Driver S σ) (c : Cursor S σ) (rev : Bytes) :
    Bytes → Option (Cursor S σ × Bytes)
  | [] => some (c,rev.reverse)
  | b::bs => do
    let (next,out) ← p.step c b
    loop p next (out.reverseAux rev) bs

def packet (p : Driver S σ) (c : Cursor S σ) (xs : Bytes) := loop p c [] xs

def packets (p : Driver S σ) (c : Cursor S σ) : List Bytes → Option Bytes
  | [] => if p.atEnd c then some [] else none
  | xs::xss => do
    let (t,a) ← p.packet c xs
    let z ← p.packets t xss
    return a++z

theorem loop_eq (p : Driver S σ) (c : Cursor S σ) (rev xs : Bytes) :
    p.loop c rev xs = (p.feed c xs).map (fun v => (v.1,rev.reverse ++ v.2)) := by
  induction xs generalizing c rev with
  | nil => simp [loop,feed]
  | cons b bs ih =>
    rw [loop,feed]
    cases p.step c b with
    | none => rfl
    | some v =>
      obtain ⟨t,a⟩ := v
      simp only [Option.bind_eq_bind,Option.bind_some,ih]
      cases p.feed t bs <;> simp [List.reverseAux_eq,List.append_assoc]

theorem packet_eq (p : Driver S σ) (c : Cursor S σ) (xs : Bytes) :
    p.packet c xs = p.feed c xs := by
  rw [packet,loop_eq]
  cases p.feed c xs <;> rfl

theorem packet_law (p : Driver S σ) (c : Cursor S σ) (xs ys : Bytes) :
    p.packet c (xs++ys) = (do
      let (s,a) ← p.packet c xs
      let (t,b) ← p.packet s ys
      some (t,a++b)) := by
  simp only [packet_eq,feed_append]

theorem packets_eq (p : Driver S σ) (c : Cursor S σ) (xss : List Bytes) :
    p.packets c xss = p.finish c xss.flatten := by
  induction xss generalizing c with
  | nil => rfl
  | cons xs xss ih =>
    rw [packets,packet_eq,List.flatten_cons,finish,feed_append]
    cases p.feed c xs with
    | none => rfl
    | some v =>
      obtain ⟨t,out⟩ := v
      simp only [Option.bind_eq_bind,Option.bind_some,ih,finish]
      cases p.feed t xss.flatten <;> simp
      split <;> rfl

/-- Yield at the first nonempty event. The caller can release it
    immediately and pass the untouched suffix back to the same driver. -/
def pull (p : Driver S σ) (c : Cursor S σ) : Bytes → Option (Cursor S σ × Bytes × Bytes)
  | [] => some (c,[],[])
  | b::bs => do
    let (t,a) ← p.step c b
    if a = [] then pull p t bs else some (t,a,bs)

theorem pull_eq (p : Driver S σ) (c : Cursor S σ) (xs : Bytes) :
    p.feed c xs = (do
      let (t,a,r) ← p.pull c xs
      if r = [] then some (t,a)
      else
        let (u,z) ← p.feed t r
        some (u,a++z)) := by
  induction xs generalizing c with
  | nil => rfl
  | cons b bs ih =>
    rw [feed,pull]
    cases p.step c b with
    | none => rfl
    | some v =>
      obtain ⟨t,out⟩ := v
      simp only [Option.bind_eq_bind,Option.bind_some]
      by_cases empty : out = []
      · rw [ite_eq_left empty,empty]
        apply Eq.trans _ (ih t)
        cases p.feed t bs <;> rfl
      rw [ite_eq_right empty,Option.bind_some]
      split
      next e => change bs = [] at e;subst bs;simp [feed]
      next => rfl

theorem progress_pull {p : Driver S σ} {c t : Cursor S σ} {xs out rest : Bytes}
    (got : p.pull c xs = some (t,out,rest)) :
    (xs ≠ [] → rest.length < xs.length) ∧
    (out = [] → rest = []) ∧ ∃ pre, xs = pre++rest ∧ p.feed c pre = some (t,out) := by
  induction xs generalizing c with
  | nil =>
    cases got
    exact ⟨by simp,fun _ => rfl,[],rfl,rfl⟩
  | cons b bs ih =>
    rw [pull] at got
    obtain ⟨⟨u,a⟩,step,hit⟩ := Option.bind_eq_some_iff.mp got
    dsimp only at hit
    split at hit
    next empty =>
      subst a
      obtain ⟨_,nil,pre,rfl,run⟩ := ih hit
      refine ⟨by simp;omega,nil,b::pre,rfl,?_⟩
      simp [feed,step,run]
    next emitted =>
      cases hit
      exact ⟨by simp,fun h => False.elim (emitted h),[b],rfl,by simp [feed,step]⟩

def Bounded (p : Driver S σ) (maxBytes : Nat) :=
  ∀ c b t out, p.step c b = some (t,out) → out.length ≤ maxBytes

theorem pull_limit {p : Driver S σ} {n : Nat} (bound : p.Bounded n)
    {c t : Cursor S σ} {xs out rest : Bytes} (got : p.pull c xs = some (t,out,rest)) :
    out.length ≤ n := by
  induction xs generalizing c with
  | nil => cases got;exact Nat.zero_le _
  | cons b bs ih =>
    rw [pull] at got
    obtain ⟨⟨u,a⟩,step,hit⟩ := Option.bind_eq_some_iff.mp got
    dsimp only at hit
    split at hit
    · exact ih hit
    · cases hit;exact bound _ _ _ _ step

end RCompress.Wire.Driver
