import RCompress.Formats.Deflate.Coupled.WindowMinimum

namespace RCompress.Deflate.Coupled.Nibble
open RCompress.Deflate.Dynamic LZ Wire PrefixCode

def run := List.replicate 259 (0 : UInt8)
def repeated := [Token.lit 0,Token.copy 1 258]
def matchBytes := pack (fixedBlock true repeated)

theorem singleCopy : Expands Deflate.limits [] repeated run := by
  rw [repeated,expands_cons]
  refine ⟨[0],List.replicate 258 0,rfl,?_,by rw [run,List.replicate_succ];rfl⟩
  rw [expands_cons]
  refine ⟨List.replicate 258 0,[],?_,.nil _,(List.append_nil _).symm⟩
  refine ⟨by decide,List.length_replicate,by decide,by decide,?_⟩
  intro i bound
  rw [List.length_replicate] at bound
  change (List.replicate 258 (0 : UInt8))[i]? = (List.replicate 259 (0 : UInt8))[0+i]?
  rw [Nat.zero_add,List.getElem?_replicate_of_lt bound,List.getElem?_replicate_of_lt (by omega)]

theorem counterexample :
    Stream .complete 32768 [] run matchBytes ∧ matchBytes.length = 4 ∧
    (∀ tie, 141 ≤ (write run tie).length) := by
  refine ⟨(StreamBits.last (fixed_block singleCopy .complete true 0)).pack,
    by rw [matchBytes,pack_length];decide +kernel,?_⟩
  intro tie
  have len : List.length run = 259 := List.length_replicate
  unfold write
  cases dispatch run tie with
  | stored => rw [Program.writes,store_size,len];omega
  | fixedOnly => rw [Program.writes,fixedLen,fixedBytes,len];omega
  | packed a =>
    have := (span a).1
    simp only [Program.writes,Array.length_toList,(allocation a run).1,len]
    omega

end RCompress.Deflate.Coupled.Nibble
