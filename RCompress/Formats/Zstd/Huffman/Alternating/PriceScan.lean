import RCompress.Formats.Zstd.Huffman.Alternating.PriceCursor

namespace RCompress.Zstd.Huffman.Alternating
open Wire FSE

def prepare (t : Table) (count : Nat) : Bank :=
  let rows := Array.ofFn (fun i : Fin count => t.compileOne i.val)
  fun x => match rows[x]? with
    | some r => r
    | none => t.index x

theorem prepared (t : Table) (count : Nat) : prepare t count = t.index := by
  funext i
  simp only [prepare,Array.getElem?_ofFn,Table.compileOne_eq]
  by_cases hi : i < count <;> simp [hi]

variable {t : Table} {i j : Nat} {ws : List Nat} {bs : Bits}

theorem estimate (ready : ∀ x ∈ ws, t.Layout x)
    (ok : encodeDual t ws = some (i,j,bs)) :
    forecast t.index ws = some ⟨i,j,bs.length⟩ := by
  induction ws using encodeDual.induct generalizing i j bs with
  | case1 | case2 => contradiction
  | case3 x y =>
    rw [encodeDual,finalPair] at ok
    obtain ⟨_,first,tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,second,tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp tail
    split at done
    · cases done
      simp [forecast,start,Table.index,first,second]
    · contradiction
  | case4 x y z tail ih =>
    obtain ⟨head,next⟩ := List.forall_mem_cons.mp ready
    obtain ⟨k,data,code,step,edge,rfl⟩ := unwind (by simp) ok
    have later := ih next step
    simp only [forecast,later,Option.bind_eq_bind,Option.bind_some,advance,fee_edge head edge,
      List.length_append,Nat.add_comm,Option.pure_def]

def payloadPrice (t : Table) (count : Nat) (ws : List Nat) : Option Nat :=
  (forecast (prepare t count) ws).map (fun p => (t.log+t.log+p.bill)/8+1)

theorem price_eq (count : Nat) (ready : ∀ x ∈ ws, t.Layout x) (raw : Bytes)
    (ok : writeDuo t ws = some raw) :
    payloadPrice t count ws = some raw.length := by
  obtain ⟨⟨p,q,code⟩,hit,done⟩ := Option.bind_eq_some_iff.mp ok
  cases done
  simp only [payloadPrice,prepared,estimate ready hit,Option.map_some,Reverse.finish_size,
    List.length_append,high_length]

end RCompress.Zstd.Huffman.Alternating
