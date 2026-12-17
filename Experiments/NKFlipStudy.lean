import RCompress.Formats.Container.Profiles.FlagInvolution

namespace Experiments.NKFlipStudy

open RCompress RCompress.Container RCompress.Container.Profiles

def run : IO Unit := do
  IO.println "version,bitTwo,flags,retainedHigh,changed,consistent,twice"
  for v in [0:4] do
    for bit in [0:2] do
      let mut checks := 0
      for hi in [0:32] do
        let a := (hi*8+bit*4+v).toUInt8
        let b := toggle a
        unless b != a && b.toNat/8 == hi && b.toNat%4 == v && toggle b == a do
          throw <| IO.userError "bit locality"
        for convention in [Convention.main,.ordering] do
          let p := Profile.mk convention false
          unless (reverseProfile p).convention.footer b == convention.footer a do
            throw <| IO.userError "interpretation"
          checks := checks+1
      IO.println s!"{v},{bit},32,32,32,{checks},32"

end Experiments.NKFlipStudy
