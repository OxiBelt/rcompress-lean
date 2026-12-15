import RCompress.Formats.Container.PositionTransfer

open RCompress RCompress.Container Experiments.Box
namespace NMoveStudy

def key := Highway.packet ((List.range 32).map UInt8.ofNat)
def digest := Highway.digest key [1,2,3]
def table := (Shared.File.mk [11,12] {}).put

def base : Bank :=
  ⟨[⟨30,Store.header,table⟩,⟨20,⟨.repeated false,.raw⟩,[7]⟩,⟨16,Store.header,[3]⟩,
    ⟨11,⟨.data .middle plainFlags,.raw⟩,[2]⟩,⟨5,⟨.data .first hiddenFlags,.raw⟩,[1]⟩],
   [⟨30,30,true,table⟩,⟨5,16,true,[1,2,3]⟩]⟩

def choices : List (List Ref) :=
  [[⟨false,.hash digest⟩],[⟨false,.hash (List.replicate 32 0)⟩],
    [⟨false,.chunk 5⟩,⟨true,.resource 30⟩,⟨false,.chunk 16⟩],
    [⟨true,.resource 30⟩,⟨true,.chunk 30⟩]] ++
    [false,true].flatMap fun b => [0,5,11,16,20,30,31].flatMap fun n =>
      [[⟨b,.resource n⟩],[⟨b,.chunk n⟩]]

def run (cut width : Nat) (repeatOnly : Bool) : IO Unit := do
  let f := Transport.shift cut width
  let kind := if repeatOnly then Kind.repeated true else Store.header.kind
  let moved := Transport.bank f base
  let mut changed := 0
  let mut tests := 0
  let mut found := 0
  for pos in [5,11,16,17,20,25,30,41] do
    for order in [true,false] do
      for blocked in [true,false] do
        let p : Policy :=
          {key := some key,external := fun _ => some [1,2,3]
           reversePrefixes := order,forbidSingleSerialized := blocked}
        for rs in choices do
          let old := Assembly.get p base kind pos rs
          let same := Assembly.get p moved kind (f pos) (rs.map (Transport.ref f))
          let stale := Assembly.get p moved kind (f pos) rs
          unless old == same do throw <| IO.userError "transport"
          if old.isSome then found := found+1
          if old != stale then changed := changed+1
          tests := tests+1
  IO.println s!"{cut},{width},{repeatOnly},{tests},{found},{changed}"

end NMoveStudy

def main : IO Unit := do
  IO.println "cut,width,repeat_only,tests,accepted,stale_changed"
  for cut in [0,5,6,11,16,17,20,30,31,42] do
    for width in [0,5,9,127] do
      for repeatOnly in [true,false] do NMoveStudy.run cut width repeatOnly
