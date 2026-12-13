import RCompress.Formats.Brotli.FlatLiteral
import RCompress.Pipeline.WriterFold

namespace RCompress.Brotli.Write
open Wire Uniform

def preamble (b : Book) (n : Nat) : Bits :=
  false :: (finalHeader n ++ (literalBooks b n ++ tailOf (fillCommand n)))

def cells (b : Book) := Array.ofFn fun i : Fin 256 => Reservoir.ofBits ((b.word i.val).take 15)
def field (a : Array Reservoir) (x : UInt8) := a[x.toNat]?.getD ⟨0,0⟩
def flag (x : Bool) := Reservoir.ofBits [x]
def packState (limit : Nat) (b : Book) (xs : Bytes) :=
  let start := Writer.feed limit flag {} (preamble b xs.length)
  Writer.feed limit (field (cells b)) start xs
def packed (b : Book) (xs : Bytes) := (packState 64 b xs).finish

variable {b : Book} {xs : Bytes} {n s : Nat} {c : Code} {bs : Bits}

theorem max_width (read : (prefixCode n).accepts c bs) (i : Nat) : (c.word i).length ≤ 15 := by
  have run := (prefixCode n).run_append read []
  rw [prefixCode,Grammar.run_bind] at run
  obtain ⟨⟨mode,tail⟩,_,body⟩ := Option.bind_eq_some_iff.mp run
  dsimp only at body
  split at body
  · rw [simple,Grammar.run_bind] at body
    obtain ⟨⟨_,_⟩,_,more⟩ := Option.bind_eq_some_iff.mp body
    simp only [Grammar.run_bind] at more
    obtain ⟨⟨_,_⟩,_,rest⟩ := Option.bind_eq_some_iff.mp more
    have simpleMax {ids : List Nat} {skew : Bool} (ok : simpleBook n ids skew = some c) :
        (c.word i).length ≤ 15 := by
      unfold simpleBook at ok
      split at ok
      · split at ok
        · cases ok;exact Nat.zero_le _
        obtain ⟨fit,_,rfl⟩ := Run.complete_inv ok
        exact Nat.le_trans (Run.size_cap fit i) (by decide)
      · contradiction
    split at rest <;> rw [Grammar.run_bind] at rest <;>
      obtain ⟨⟨_,_⟩,_,last⟩ := Option.bind_eq_some_iff.mp rest <;>
      exact simpleMax (require_iff.mp last).1
  · simp only [complex,Grammar.run_bind] at body
    obtain ⟨⟨_,_⟩,_,rest⟩ := Option.bind_eq_some_iff.mp body
    obtain ⟨⟨_,_⟩,_,last⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨fit,_,rfl⟩ := Run.complete_inv (require_iff.mp last).1
    exact Run.size_cap fit i

theorem cell (b : Book) (x : UInt8) :
    field (cells b) x = Reservoir.ofBits ((b.word x.toNat).take 15) := by
  simp [field,cells,x.toNat_lt]

theorem capped (b : Book) (x : UInt8) :
    (field (cells b) x).Valid ∧ (field (cells b) x).size ≤ 15 := by
  rw [cell]
  exact ⟨Reservoir.ofBits_valid _,by simp [Reservoir.ofBits];omega⟩

theorem storage (room : 22 ≤ n) (b : Book) (xs : Bytes) :
    Writer.Limited n (packState n b xs) := by
  have start := Writer.fit_all (xs := preamble b xs.length) (encode := flag)
    (show Writer.Limited n {} from ⟨Writer.initial,Nat.zero_le _⟩)
    (fun _ _ => ⟨Reservoir.ofBits_valid _,by change 1+7 ≤ n;omega⟩)
  apply Writer.fit_all start
  intro x _
  obtain ⟨ok,len⟩ := capped b x
  exact ⟨ok,by omega⟩

theorem state_bits (n : Nat) (book : b.Sends 256 (symbols xs)) :
    (packState n b xs).bits = false :: block b xs := by
  obtain ⟨code,accepted,live⟩ := book
  have unroll : List.flatMap (fun x => (field (cells b) x).bits) xs = emit b xs := by
    rw [emit,List.flatMap_def,List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro x m
    obtain ⟨_,eq⟩ := agreement live x m
    rw [cell,eq,List.take_of_length_le (max_width accepted _),Reservoir.bits_ofBits]
  obtain ⟨start,first⟩ := Writer.feed_ok (limit := n) (xs := preamble b xs.length)
    (encode := flag) Writer.initial (fun _ _ => Reservoir.ofBits_valid _)
  obtain ⟨_,last⟩ := Writer.feed_ok (limit := n) (xs := xs) (encode := field (cells b))
    start (fun _ _ => (capped b _).1)
  have initial : Writer.bits {} = [] := rfl
  rw [packState,last,unroll,first,initial]
  simp [flag,preamble,block,List.append_assoc]

theorem packed_eq (book : b.Sends 256 (symbols xs)) : packed b xs = write b xs := by
  rw [packed,Writer.finish_eq (storage (by decide : 22 ≤ 64) _ _).1,state_bits _ book];rfl

end RCompress.Brotli.Write
