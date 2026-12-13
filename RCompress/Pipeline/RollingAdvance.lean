import RCompress.Formats.Brotli.RollingFeed

namespace RCompress.Brotli.Rolling
open Wire

inductive Next where
  | pause (state : State) (bs : Bits)
  | more (state : State) (bs : Bits)

def baseline (k : Nat) (s : State) (bs : Bits) : Next :=
  match read s bs with
  | none => .pause s bs
  | some (t,r) =>
    if t.demand ≤ k ∧ progress s t bs r then .more t r else .pause s bs

def attempt (limit : Nat) (e : Environment) (b : Bank) (last : Bool) (c : Coding)
    (s : Categories) (k : Nat) (op : Instruction) (bs r : Bits) :=
  let stop := fun (_ : Unit) => Next.pause (.body e b last c s k) bs
  if op.sized then
    match Resume.prepare e b.size k op with
    | none => stop ()
    | some effect =>
      let used := op.literals.length + effect.length
      let rest := k-used
      if b.size + used + rest ≤ limit ∧
          Brotli.progress b.size (b.size+used) s op.categories bs r then
        let next := (b.add op.literals).commit e effect
        .more (.body e next last c op.categories rest) r
      else stop ()
  else stop ()

def advance (limit : Nat) (u : State) (bs : Bits) : Next :=
  match u with
  | .body e b last c s (k+1) =>
    match (instruction e.context c s b.recent (b.prior 1) (b.prior 2) (k+1)).run bs with
    | none => .pause u bs
    | some (op,r) => attempt limit e b last c s (k+1) op bs r
  | _ => baseline limit u bs

variable {sent : Bytes} {e : Environment} {b : Bank} {h : History} {effect : Resume.Effect}
  {k : Nat} {op : Instruction} {u v : State} {bs r : Bits}

theorem committed (ok : b.Valid (capacity e) sent h)
    (yes : Resume.prepare e b.size k op = some effect) :
    ((b.add op.literals).commit e effect).size = b.size+(op.literals.length + effect.length) := by
  rw [(ok.issue yes).size,ok.size]
  exact Resume.commit_size _ (by rwa [← ok.size])

theorem advance_eq (live : Working u) (limit : Nat) (bs : Bits) :
    advance limit u bs = baseline limit u bs := by
  obtain ⟨_,_,ok⟩ := live
  cases ok with
  | @body _ e b h f c s k valid =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [advance,baseline,read,command,Nat.succ_ne_zero,↓reduceIte]
      cases (instruction e.context c s b.recent (b.prior 1) (b.prior 2) (k+1)).run bs with
      | none => rfl
      | some pair =>
        obtain ⟨op,r⟩ := pair
        simp only [Option.bind_eq_bind,Option.bind_some,attempt]
        split
        · cases hit : Resume.prepare e b.size (k+1) op with
          | none => rfl
          | some effect =>
            simp only [Option.bind_some,Option.pure_def,progress,State.demand,State.stored,
              State.rank,Brotli.progress,committed valid hit,Nat.add_lt_add_iff_right]
            rfl
        · rfl
  | _ => rfl

theorem progressing (live : Working u) (next : advance k u bs = .more v r) :
    read u bs = some (v,r) ∧ v.demand ≤ k ∧ progress u v bs r := by
  rw [advance_eq live,baseline] at next
  split at next
  · contradiction
  next hit =>
    split at next
    next on => cases next;exact ⟨hit,on⟩
    next => contradiction

theorem paused (live : Working u) (stay : advance k u bs = .pause v r) :
    u = v ∧ bs = r ∧ pump k u bs live = ⟨u,bs,live⟩ := by
  rw [advance_eq live,baseline] at stay
  split at stay
  next miss =>
    cases stay;rw [pump];split
    · simp
    next got => rw [miss] at got;contradiction
  next hit =>
    split at stay
    · contradiction
    next off =>
      cases stay;rw [pump]
      split
      · simp
      next read =>
        rw [hit] at read
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj read)
        simp [off]

end RCompress.Brotli.Rolling
