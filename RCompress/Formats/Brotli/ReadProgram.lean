import RCompress.Formats.Brotli.ReadModeRow

namespace RCompress.Brotli.Bridge
open Wire Resize

def readProgram (e : Environment) (pos : Nat) (h : History) (credit : Nat) :
    Nat → Bits → Option (Parsed (List Row))
  | 0,_ => none
  | fuel+1,bits => do
    let step ← readRow e pos h credit bits
    let (last,row) := step.value
    if last then return ⟨[row],step.output,step.rest,step.demand⟩
    let nextPos := pos+(bits.length-step.rest.length)
    let nextLimit := credit-(step.output.bytes.size-h.bytes.size)
    let later ← readProgram e nextPos step.output nextLimit fuel step.rest
    return ⟨row::later.value,later.output,later.rest,max step.demand later.demand⟩

variable {e : Environment} {h out : History} {pos k fuel : Nat}
  {rs : List Row} {ss : List Site} {bs : Bits} {res : Parsed (List Row)}

theorem Program.read (ok : Program e h out rs ss) (credit : out.bytes.size ≤ h.bytes.size+k)
    (enough : rs.length ≤ fuel) (pos : Nat) (rest : Bits) :
    readProgram e pos h k fuel (render e.large pos rs ++ rest) =
      some ⟨rs,out,rest,bound ss⟩ := by
  induction ok generalizing pos k fuel with
  | last head =>
    cases fuel with
    | zero => simp at enough
    | succ f =>
      rw [render,render,List.append_nil,readProgram,head.read credit]
      rfl
  | @more h mid out row rows xs ys head later ih =>
    cases fuel with
    | zero => simp at enough
    | succ f =>
      rw [List.length_cons] at enough
      have length := (later.erase 0).grows
      have start := (head.erase pos).grows
      have room : mid.bytes.size ≤ h.bytes.size+k := by omega
      have left : out.bytes.size ≤ mid.bytes.size + (k-(mid.bytes.size-h.bytes.size)) := by omega
      rw [render,List.append_assoc,readProgram,head.read room]
      simp only [Option.bind_eq_bind,Option.bind_some,Bool.false_eq_true,↓reduceIte,
        List.length_append,Nat.add_sub_cancel,ih left (Nat.le_of_succ_le_succ enough),
        Option.pure_def,Resize.append]

theorem program_sound (got : readProgram e pos h k fuel bs = some res) :
    res.output.bytes.size ≤ h.bytes.size+k ∧ res.value.length ≤ fuel ∧
    ∃ ss, Program e h res.output res.value ss ∧
      bs = render e.large pos res.value ++ res.rest ∧ res.demand = bound ss := by
  induction fuel generalizing pos h k bs res with
  | zero => contradiction
  | succ fuel ih =>
    rw [readProgram] at got
    obtain ⟨⟨⟨last,row⟩,mid,rest,peak⟩,first,more⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨credit,xs,head,eq,amount⟩ := readRow_sound first
    dsimp only at credit head eq amount
    cases last with
    | true =>
      cases more
      exact ⟨credit,by simp,_,.last head,by simpa only [render,List.append_nil] using eq,amount⟩
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte,Option.bind_eq_bind] at more
      obtain ⟨next,read,endEq⟩ := Option.bind_eq_some_iff.mp more
      cases endEq
      have count : bs.length-rest.length = (row.bits e.large pos).length := by
        rw [eq,List.length_append,Nat.add_sub_cancel]
      rw [count] at read
      obtain ⟨room,limit,ys,tail,body,maxEq⟩ := ih read
      have growth := (head.erase pos).grows
      refine ⟨?_,Nat.succ_le_succ limit,_,.more head tail,?_,?_⟩
      · dsimp only; omega
      · dsimp only
        rw [eq,body,render,List.append_assoc]
      · simp only [Resize.append,amount,maxEq]

theorem program_iff :
    readProgram e pos h k fuel bs = some res ↔
    res.output.bytes.size ≤ h.bytes.size+k ∧ res.value.length ≤ fuel ∧
    ∃ ss, Program e h res.output res.value ss ∧
      bs = render e.large pos res.value ++ res.rest ∧ res.demand = bound ss := by
  refine ⟨program_sound,?_⟩
  rintro ⟨credit,enough,_,run,rfl,amount⟩
  rw [run.read credit enough,← amount]

end RCompress.Brotli.Bridge
