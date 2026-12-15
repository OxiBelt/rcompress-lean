import RCompress.Formats.Container.LayoutRefusal

open RCompress RCompress.Container RCompress.Container.Stream

namespace LDeadStudy

def meter (p : Profile) (xs : Bytes) : Nat × Nat × Nat := Id.run do
  let some f := Frame.parse xs | return (0,0,0)
  let mut s := LayoutState.start p f.flags
  let mut calls := 0
  for a in f.entries do
    calls := calls+1
    let some u := LayoutState.attempt p s a
      | return (1,1,f.chunks.length-calls)
    s := u
  return (1,0,0)

def inputs (xs : Bytes) :=
  xs :: (List.range xs.length).flatMap fun i =>
    (List.range 8).map fun bit => xs.modify i (· ^^^ (1 <<< UInt8.ofNat bit))

def run (label : String) (p : Profile) (xs : Bytes) : IO Unit := do
  let mut all := 0
  let mut parsed := 0
  let mut dead := 0
  let mut skipped := 0
  let mut accepted := 0
  for trial in inputs xs do
    let (wire,stop,saved) := meter p trial
    let ok := (inspect p trial).isSome
    let q := (LayoutState.early p).packets full [trial.take 5,[],trial.drop 5]
    unless ok == q.isSome && !(ok && stop == 1) do throw <| IO.userError "stop"
    accepted := accepted+ok.toNat
    all := all+1
    parsed := parsed+wire
    dead := dead+stop
    skipped := skipped+saved
  IO.println s!"{label},{p.convention == .ordering},{p.paddingAfterFooter},{all},{parsed},{accepted},{dead},{skipped}"

end LDeadStudy

def main : IO Unit := do
  IO.println "case,ordering_bit,allow_padding,tests,complete_syntax,accepted,dead,skipped_chunks"
  for c in [Convention.main,.ordering] do
    for pad in [false,true] do
      let p : Profile := ⟨c,pad⟩
      for (name,xs) in LayoutTests.files p do
        LDeadStudy.run name p xs
