import RCompress.Formats.Gzip.CTagsModel

open RCompress Gzip Gzip.Resume.Language

namespace CTagsStudy

def test (crc extra : Bool) (m : Nat) : IO Unit := do
  let group := flags crc extra m
  let mut cases := 0
  let mut tags := 0
  for f in group do
    for n in [0,1,5,32,255] do
      let b : Base := ⟨f,n*257+91,255,3⟩
      let body := List.replicate n 97
      let h : Header := ⟨b,if extra then List.replicate n 253 else [],
        if b.flag 3 then body else [],if b.flag 4 then body else []⟩
      let data := h.core.drop 4
      let trailer := tag (advance (beginAt f).crc data)
      let packet := opening f ++ data ++ trailer
      unless h.bytes == packet && (stage f).m == m && readHeader (packet++[3,4]) == some (h,[3,4]) do
        throw <| IO.userError "opening"
      if crc then
        let alt := packet.modify (packet.length-1) (· ^^^ 1)
        unless (readHeader alt).isNone do throw <| IO.userError "checksum"
        tags := tags+1
      cases := cases+1
  IO.println s!"{crc},{extra},{m},{group.length},{cases},{tags}"

end CTagsStudy

def main : IO Unit := do
  IO.println "fhcrc,extra,strings,flags,cases,bad_crc"
  for crc in [false,true] do
    for extra in [false,true] do
      for m in [:3] do CTagsStudy.test crc extra m
