import RCompress.Formats.Container.Store
import RCompress.Formats.Container.Profiles.LatestSurvivor

namespace Experiments.NKPeakStudy

open RCompress RCompress.Container RCompress.Container.Profiles

def run : IO Unit := do
  IO.println "name,tail,entries,main,ordering,joint,separate,saved"
  let item := Store.piece [18]
  let foot := Piece.footer ⟨0,0⟩
  let sequences := [("plain",[item]),("directory",Builder.complete [item,item]),
    ("repeated",[item,foot,foot]),("late",[item,foot,.padding 0]),
    ("orphan",[item,foot,item])]
  for (label,ps) in sequences do
    for n in [0,1,3,7,16,32,128] do
      let entries := Builder.rows (ps++List.replicate n item)
      let m := Profiles.begin 4
      let first := probes relaxed (m.read relaxed) entries
      let second := probes other (m.read other) entries
      let both := sharedProbes m entries
      let mut direct := 0
      let mut state := m
      for x in entries do
        state := state.update x
        if blocked state then break
        direct := direct+1
      unless both == direct && both == max first second && both ≤ entries.length do
        throw <| IO.userError "surviving prefix"
      IO.println s!"{label},{n},{entries.length},{first},{second},{both},{first+second},{first+second-both}"

end Experiments.NKPeakStudy
