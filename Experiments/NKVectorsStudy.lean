import RCompress.Formats.Brotli.Builtin
import RCompress.Formats.Container.Profiles.ProfileVectors
import RCompress.Experiments.Archive

namespace Experiments.NKVectorsStudy

open RCompress RCompress.Container RCompress.Container.Profiles

def run : IO Unit := do
  IO.println "shape,toggled,bytes,grant,cap,syntaxMask,acceptedMask,visible,remaining"
  let some std := Brotli.standard | throw <| IO.userError "standard"
  let key := Highway.packet ((List.range 32).map UInt8.ofNat)
  let policy : Policy := {key := some key}
  let rich := Builder.emit {} (Experiments.Box.annotated key)
  let repeated := Experiments.Box.rawRepeat [65,66,67] 13
  let kept := Experiments.Box.keepPair Experiments.Interrupt.five 10 2 3
  let late := Frame.put 4 [Store.piece [1,2],.footer ⟨0,0⟩,.padding 0]
  let cases := [("keyed",rich),("prefix",repeated),("split",kept),("late",late),
    ("cut",rich.dropLast),("broken",rich.set 0 0),("empty",[])]
  for (label,raw) in cases do
    for switched in [false,true] do
      let xs := if switched then Profiles.convert raw else raw
      let packets := (xs.take 19).map (fun x => [x]) ++ [[],xs.drop 19]
      for k in [0,5,16,55,56,128] do
        for cap in [0,3,8,64,4096] do
          let layout := checkAll cap packets
          let response := readAll policy std k cap packets
          let mut accepted := 0
          for p in profiles do
            let expected := Container.Stream.Extraction.decode (under policy p) std k cap packets
            unless Profiles.select p response == expected do throw <| IO.userError "project"
            if expected.isSome then accepted := accepted+1
          unless (accepted > 0) == response.isSome do throw <| IO.userError "verdict"
          let actual := response.map (fun z => Profiles.rank z.1) |>.getD 0
          let volume := response.map (fun z => z.2.1.visible.flatten.length) |>.getD 0
          let left := response.map (fun z => z.2.2) |>.getD 0
          if raw != [] && label != "cut" && label != "broken" && k == 128 && cap == 4096 then
            unless actual != 0 do throw <| IO.userError "positive archive"
          IO.println s!"{label},{switched},{xs.length},{k},{cap},{Profiles.rank layout},{actual},{volume},{left}"

end Experiments.NKVectorsStudy
