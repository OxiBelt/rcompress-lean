import RCompress.Formats.Zstd.Huffman.Reduction.GlobalMinima

namespace RCompress.Zstd.Huffman.Reduction
open Wire FSE Alternating

/-- One initialization across the entire family. -/
def winners := (ledger reduced).toArray

def decision (a : Pairs.Origin) := winners[a.val]?.getD none

def header (a : Pairs.Origin) : Bytes :=
  ((decision a).bind (fun c => c.1.send (Pairs.weights a))).getD []

def price (a : Pairs.Origin) := ((decision a).map Prod.snd).getD 0

theorem winnerVector (a : Pairs.Origin) :
    BookSpec (Pairs.book a) (header a) ∧ (header a).length = price a ∧
    price a ≤ 36 ∧ ∀ other, BookSpec (Pairs.book a) other → price a ≤ other.length := by
  obtain ⟨cheap,hit,_,cap,low⟩ := exactBook a
  have candidate : Rival reduced (Pairs.weights a) cheap := (successful hit).1
  obtain ⟨p,n,bytes,chosen,ok,valid,len,le⟩ := pick candidate
  have eq : decision a = some (p,n) := by
    rw [decision,winners,List.getElem?_toArray,chosen,Option.getD_some]
  have room := (witness a).2.1
  simp only [header,price,eq,Option.bind_some,Option.map_some,ok,Option.getD_some]
  exact ⟨Pairs.transmitted valid,len,by omega,fun other h => Nat.le_trans le (low other h)⟩

theorem get (a : Pairs.Origin) (rest : Bytes) :
    readBook (header a++rest) = some (Pairs.book a,rest) :=
  book_iff.mpr ⟨_,(winnerVector a).1,rfl⟩

end RCompress.Zstd.Huffman.Reduction
