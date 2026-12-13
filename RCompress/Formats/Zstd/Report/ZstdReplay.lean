import RCompress.Formats.Zstd.Report.ZstdLiteral

namespace RCompress.Zstd.Report
open Wire LZ SplitReplay

/-- Check grammar and available input before using a lower bound
    on the output of the block. -/
def violation (src : Sources) (distance position got k cap spent : Nat) (q : Sequence) :=
  if ¬sized q then Fault.sequences
  else if got ≠ q.literals then .shortPool q.literals got
  else if distance = 0 then .offset q.offset
  else if src.dict.size + position + got < distance then
    .unavailable distance (src.dict.size+position+got)
  else if ¬src.access (position+q.literals) distance then .distance distance src.window
  else exceeded k cap (spent+(q.literals+q.length))

def replay (src : Sources) (k cap : Nat) (r : Repeats) (s : Tape) (position spent : Nat)
    (pool : Bytes) : List Sequence → Result (Tape × Repeats)
  | [] =>
    if pool.length ≤ min k cap-spent then .ok (s.append pool,r)
    else .error (exceeded k cap (spent+pool.length))
  | q::qs => do
    let next ← require (.offset q.offset) (resolve r q.literals q.offset)
    let front := pool.take q.literals
    let used := q.literals+q.length
    if sized q ∧ front.length = q.literals ∧
        src.access (position+q.literals) next.first ∧ 0 < next.first ∧
        next.first ≤ src.dict.size+position+front.length ∧ used ≤ min k cap-spent then
      let data := fetch (s.append front) src.dict (position+q.literals) next.first q.length
      replay src k cap next data (position+used) (spent+used) (pool.drop q.literals) qs
    else .error (violation src next.first position front.length k cap spent q)

theorem replay_eq (src : Sources) (k cap : Nat) (r : Repeats) (s : Tape) (position spent : Nat)
    (pool : Bytes) (qs : List Sequence) :
    (replay src k cap r s position spent pool qs).toOption =
      loop src r s position pool (min k cap-spent) qs := by
  induction qs generalizing r s position spent pool with
  | nil => rw [replay,loop];split <;> rfl
  | cons q qs ih =>
    rw [replay,bind,erased,loop]
    cases resolve r q.literals q.offset with
    | none => rfl
    | some next =>
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      split
      · rw [ih,Nat.sub_sub]
      · rfl

def expand (src : Sources) (old : Tracks) (ring : Ring) (position k : Nat) (b : Block) :
    Result (Buffer × Tracks) := do
  let cap := blockLimit src.window
  if b.kind = 2 then
    let (pool,tree,rest) ← literals old.tree k cap b.payload
    let (seqs,tables) ← require .sequences (Seq.readSection old.tables rest)
    let (out,r) ← replay src k cap old.repeats ⟨ring,#[]⟩ position 0 pool seqs
    return (out.out,⟨r,tree,tables⟩)
  else
    let reason := if b.size ≤ min k cap then Fault.block else exceeded k cap b.size
    let data ← require reason (plainBlock (min k cap) b)
    return (data.toArray,old)

theorem expand_eq (src : Sources) (old : Tracks) (ring : Ring) (position k : Nat) (b : Block) :
    (expand src old ring position k b).toOption = buffered src old ring position k b := by
  dsimp only [expand,buffered];split
  · simp only [bind,erased,literals_eq,replay_eq,Nat.sub_zero,Option.bind_eq_bind]
    rfl
  · rw [bind,erased];rfl

end RCompress.Zstd.Report
