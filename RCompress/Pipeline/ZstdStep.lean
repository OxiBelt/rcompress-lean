import RCompress.Formats.Zstd.Report.ZstdProduce

namespace RCompress.Zstd.Report
open Wire Incremental

abbrev Cursor := Driver.Cursor State Phase

def deliver (s : State) {σ α : Type} (bad : Fault) (index : σ → Phase)
    (apply : α → Result (State × Bytes)) : Gate σ α → Result (Cursor × Bytes)
  | .need a => .ok (.pending s (index a),[])
  | .reject => .error bad
  | .accept v => do
    let (next,y) ← apply v
    return (.fresh next,y)

def consume (p : Policy) (s : State) (mode : Mode) (phase : Phase) (b : UInt8) :
    Result (Cursor × Bytes) :=
  match mode,phase with
  | .frames _,.inl x =>
    deliver s .opening .inl (start p s.left) (opening.next x b)
  | .payload session,.inr (.inl x) =>
    deliver s .block (fun i => .inr (.inl i)) (produce s.left session)
      ((block session.header.window).next x b)
  | .check expected,.inr (.inr x) =>
    deliver s .incompleteChecksum (fun i => .inr (.inr i)) (verify s.left expected)
      (trailer.next x b)
  | _,_ => .error .opening

theorem consume_eq (p : Policy) (s : State) (mode : Mode) (phase : Phase) (b : UInt8) :
    (consume p s mode phase b).toOption =
      Driver.settle s ((scanner p s.left mode).next phase b) := by
  cases mode with
  | frames seen =>
    cases phase with
    | inr => rfl
    | inl x =>
      dsimp only [consume,scanner,Scanner.onLeft,Scanner.embed,Scanner.filterMap]
      cases opening.next x b with
      | reject | need => rfl
      | accept y =>
        rw [deliver,bind,start_eq,Scanner.filterGate]
        cases Incremental.begin p s.left y <;> rfl
  | payload session =>
    rcases phase with _ | x | _
    · rfl
    · dsimp only [consume,scanner,Scanner.onLeft,Scanner.onRight,Scanner.embed,Scanner.filterMap]
      cases (block session.header.window).next x b with
      | reject | need => rfl
      | accept y =>
        rw [deliver,bind,produce_eq,Scanner.filterGate]
        cases Incremental.produce s.left session y <;> rfl
    · rfl
  | check expected =>
    rcases phase with _ | _ | x
    · rfl
    · rfl
    · dsimp only [consume,scanner,Scanner.onRight,Scanner.embed,Scanner.filterMap]
      cases trailer.next x b with
      | reject | need => rfl
      | accept y =>
        rw [deliver,bind,verify_eq,Scanner.filterGate]
        cases Incremental.verify s.left expected y <;> rfl

def step (p : Policy) (cursor : Cursor) (b : UInt8) : Result (Cursor × Bytes) :=
  match cursor with
  | .fresh s =>
    match (scanner p s.left s.mode).start with
    | .need phase => consume p s s.mode phase b
    | _ => .error .opening
  | .pending s phase => consume p s s.mode phase b

theorem step_eq (p : Policy) (cursor : Cursor) (b : UInt8) :
    (step p cursor b).toOption = (machine p).step cursor b := by
  cases cursor with
  | pending => exact consume_eq ..
  | fresh s =>
    rw [step,Driver.step,Driver.startByte]
    dsimp only [machine]
    cases (scanner p s.left s.mode).start <;> first | rfl | exact consume_eq ..

end RCompress.Zstd.Report
