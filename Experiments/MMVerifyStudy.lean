import RCompress.Formats.Brotli.Snapshots.Order.CompactInvariant

namespace Experiments.MMVerifyStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

def swapped : OrderDP.Codec (Nat × Nat) :=
  ⟨fun l => (l.label,l.total),fun (i,s) => ⟨s,i⟩⟩

def narrow : OrderDP.Codec (Nat × Nat) :=
  ⟨fun l => (l.label,l.total%16),fun (i,s) => ⟨s,i⟩⟩

def run : IO Unit := do
  IO.println "labels,profiles,links,scoreLost,winnerLost"
  for n in [:10] do
    let mut changed := 0
    let mut wrong := 0
    for seed in [:32] do
      let price := fun m : Nat => (m*m+seed*m+3)%31
      let good := solution n price
      let alt := swapped.optimize n price
      let rejected := narrow.optimize n price
      unless alt == good && alt.total == objective price alt.rev.reverse do
        throw <| IO.userError "format"
      if rejected.total != good.total then changed := changed+1
      if objective price rejected.rev.reverse < good.total then wrong := wrong+1
    IO.println s!"{n},32,{32*2^n},{changed},{wrong}"

end Experiments.MMVerifyStudy
