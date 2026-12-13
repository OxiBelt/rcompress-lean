import RCompress.Formats.Zstd.Huffman.BankWire
import RCompress.Formats.Zstd.GroupStream

namespace RCompress.Experiments.Bank
open Zstd.Huffman Zstd.Huffman.Dyadic

def source : Bytes :=
  List.replicate 780 6 ++ ((List.range 256).filterMap fun i =>
    if (hard ++ [5])[i]? == some 0 then none else some (UInt8.ofNat i))

def packet (four : Bool) : Bytes :=
  let book : Book := ⟨_,11,actual.capacity.1⟩
  let contents := Zstd.Literals.fresh book (send hard) four source ++ [0]
  Zstd.plainHeader.bytes ++ Zstd.Block.bytes ⟨true,2,contents.length,contents⟩

end RCompress.Experiments.Bank
