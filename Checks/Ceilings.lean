import Checks.Common

namespace Checks
open RCompress Retention Retention.Cut

private def quoteKey (q : Quote Nat Nat) :=
  (q.cost,q.wait,q.marks.map fun (a,k) => (a.state,a.item.word,k))

private def sample (index seed : Nat) : Guide Nat Nat :=
  let m := (seed+index)%4
  let pool := (List.range m).map fun j => Action.mk ((index+2*j)%4)
    (Payload.mk ((index*seed+j)%7) (10*index+j+1))
  let lo := seed%3
  let price := fun s => lo + (s*index+2*s+seed)%6
  ⟨⟨fun s => ⟨price s,10*index⟩,pool⟩,lo,fun _ => Nat.le_add_right ..⟩

def ceilings : IO Unit := do
  let mut checked := 0
  for n in [:13] do
    for seed in [:19] do
      let gs := (List.range n).map (sample · seed)
      let rows := gs.map Guide.row
      let compiled := Cut.compile (seed%4) gs
      let total := (measure rows).1 + (measure rows).2
      for s in [:4] do
        let base := solve rows s
        let shared := Cut.route gs (seed%4) s
        let (changed,hits) := query gs shared s
        verify "visit control" (hits ≤ total && quoteKey base == quoteKey changed)
        for limit in [none,some 0,some (base.cost-1),some base.cost,some (base.cost+1)] do
          let response := Cut.scan compiled.cells s limit
          verify "exact inclusive ceiling" (response.visits ≤ n &&
            (response.value.map quoteKey) == ((trim limit base).map quoteKey))
          checked := checked+1
  for n in [0,1,17,64,128,129,256] do
    let src := Zstd.Group.greedy 32 12
    let xs := (List.range n).map fun i => UInt8.ofNat ((i*i+3*i+7)%11)
    let full := Zstd.Schedule.frame (Zstd.Schedule.augmented xs) src 16 xs
    let (data,visits) := Zstd.Schedule.guarded src 16 xs
    let gs := Zstd.Schedule.prepare (Zstd.Schedule.augmented xs) src 16 xs
    verify "pruned wire" (data == full && visits ≤ work gs &&
      Zstd.Schedule.global src 16 xs == full && Zstd.decode Zstd.http n data == some xs)
  IO.println s!"{checked} bounded continuation checks with empty menus, exact ties and cache choices passed"

end Checks
