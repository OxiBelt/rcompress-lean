import RCompress.Cost.DyadicHeader

namespace RCompress.Zstd.Huffman.Dyadic
open Wire PrefixCode FSE

def charged (ws : List Nat) := ws.take (ws.length-2)
def cost (ls ws : List Nat) := bill ls (charged ws)

def size (ls ws : List Nat) := (describe ls).bytes.length + ((10+cost ls ws)/8 + 1)

variable {ls ws : List Nat} {i j : Nat} {bits : Bits}

theorem finalEmpty {t : Table} {x y : Nat} (got : finalPair t x y = some (i,j,bits)) :
    bits = [] := by
  obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp next
  split at next
  · cases next;rfl
  · contradiction

theorem raw_cost (ok : Full ls) (live : ∀ s ∈ ws, s < 12)
    (got : encodeDual (machine ls) ws = some (i,j,bits)) : bits.length = cost ls ws := by
  induction ws using encodeDual.induct generalizing i j bits with
  | case1 | case2 => contradiction
  | case3 x y =>
    rw [encodeDual] at got
    rw [finalEmpty got];rfl
  | case4 x y z ws ih =>
    obtain ⟨first,tail⟩ := List.forall_mem_cons.mp live
    rw [encodeDual] at got
    obtain ⟨⟨a,k,more⟩,hit,left⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨⟨u,head⟩,step,eq⟩ := Option.bind_eq_some_iff.mp left
    cases eq
    have len := edge ok first (Table.linear_sound step)
    rw [List.length_append,len,ih tail hit]
    simp [cost,charged,bill]

theorem duo (ok : Full ls) (live : ∀ s ∈ ws, s < 12) (long : 2 ≤ ws.length) :
    ∃ data, writeDuo (machine ls) ws = some data ∧
      data.length = (10+cost ls ws)/8+1 := by
  have all (s) (m : s ∈ ws) := layout ok (live s m)
  have width : (machine ls).cells.size = 2^(machine ls).log := build_size ..
  obtain ⟨⟨a,b,bits⟩,hit⟩ := dual_exists long all width
  have size := raw_cost ok live hit
  rw [writeDuo,hit,Option.bind_eq_bind,Option.bind_some]
  refine ⟨_,rfl,?_⟩
  rw [Reverse.finish_size,List.length_append,List.length_append,high_length,high_length,size]
  rfl

theorem compressed (ok : Full ls) (live : ∀ s ∈ ws, s < 12)
    (long : 2 ≤ ws.length) (short : ws.length ≤ 255) (fits : size ls ws < 128) :
    ∃ data, compressedWeights (describe ls) ws = some data ∧ data.length = 1+size ls ws ∧
      WeightSpec ws data := by
  obtain ⟨data,got,sz⟩ := duo ok live long
  let result := little 1 (size ls ws) ++ ((describe ls).bytes ++ data)
  have length : ((describe ls).bytes ++ data).length = size ls ws := by
    rw [List.length_append,sz];rfl
  have hit : compressedWeights (describe ls) ws = some result := by
    change writeDuo (build (describe ls).log (describe ls).weights) ws = _ at got
    simp [compressedWeights,got,length,fits,result,-List.length_append]
  exact ⟨_,hit,by rw [show result = _ from rfl,List.length_append,little_length,length],
    compressed_spec (valid ok) short hit⟩

end RCompress.Zstd.Huffman.Dyadic
