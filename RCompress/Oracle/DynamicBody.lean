import RCompress.Formats.Deflate.DynamicPass

namespace RCompress.Deflate.Reprice
open LZ RCompress.Deflate.Dynamic Wire

def bestPrice (ts : List Token) := size (Training.train ts) [] ts - 3

/-- A small exact oracle. The package-merge minimization is inside
    each parse. Neither stage assumes a common support. -/
def oracle (h xs : Bytes) := best limits h xs bestPrice

variable {h xs : Bytes} {ts : List Token} {b : Books}

theorem best_eq (ok : Expands limits h ts xs) :
    bestPrice ts = (body (Training.train ts).ll (Training.train ts).dd ts).length := by
  rw [bestPrice,size_eq _ (Training.trained ok),List.length_nil]
  omega

theorem realized (h xs : Bytes) :
    let path := oracle h xs
    let book := Training.train path
    Expands limits h path xs ∧ Ready book.ll book.dd path ∧
    HeaderSpec .complete book (Training.header book) ∧
    bestPrice path = (body book.ll book.dd path).length := by
  have ok : Expands limits h (oracle h xs) xs := best_valid ..
  exact ⟨ok,Training.trained ok,Training.header_ok _,best_eq ok⟩

theorem exact_body (ok : Expands limits h ts xs) (active : Ready b.ll b.dd ts) :
    bestPrice (oracle h xs) ≤ (body b.ll b.dd ts).length := by
  have le := best_min bestPrice ok
  rw [best_eq ok] at le
  exact Nat.le_trans le (Training.minimum ok b active)

theorem cheap_fixed {ll dd : Alphabet} (active : Ready ll dd ts) :
    Bellman.sum fixedPrice ts + 9 ≤ 9 * (body ll dd ts).length := by
  induction ts with
  | nil =>
    have pos := ll.progress active.1
    simp only [body,emit,Bellman.sum,List.map_nil,List.sum_nil];omega
  | cons t ts ih =>
    obtain ⟨ok,tail⟩ := ready_cons.mp active
    have prev := ih tail
    rw [body,List.length_append,Bellman.sum_cons]
    cases t with
    | lit x =>
      have pos := ll.progress ok
      rw [fixedPrice,emit,symbolWidth]
      repeat' first | omega | split
    | copy d n =>
      have pos := ll.progress ok.2.2.2.2.1
      have dist := dd.progress ok.2.2.2.2.2
      simp only [fixedPrice,emit,List.length_append,Band.tailBits,low_length,symbolWidth]
      repeat' first | omega | split

/-- Even an arbitrary exploratory schedule retains a fixed-block
    fallback. The competitor can use any admissible dynamic tables. -/
theorem bound (slots depth : Nat) (actions : List Policy)
    (route : (Shortest.graph h xs slots depth).Route h.length ts)
    (active : Ready b.ll b.dd ts) :
    (compress slots depth actions h xs).length ≤ (9*(body b.ll b.dd ts).length + 8)/8 := by
  let p := Training.shortest slots depth
  have old := improves slots depth actions h xs
  rw [Training.compress,(Training.pick_spec (p.valid h xs)).2] at old
  have le := Shortest.best_bits (Shortest.fast h xs slots depth) route
  have eq : (Packed.block 64 (p.tokens h xs)).length = (fixedBits (p.tokens h xs)+7)/8 :=
    Shortest.write_size (Shortest.fast h xs slots depth)
  change fixedBits (p.tokens h xs) ≤ fixedBits ts at le
  rw [Shortest.total ts] at le
  rw [eq] at old
  have := cheap_fixed active
  omega

theorem relative (slots depth : Nat) (wide : 32768 ≤ depth) (actions : List Policy) (h xs : Bytes) :
    (compress slots depth actions h xs).length ≤ (9*bestPrice (oracle h xs) + 8)/8 := by
  obtain ⟨ok,active,_,eq⟩ := realized h xs
  rw [eq]
  exact bound _ _ _ ((Graph.complete_iff (by decide : 3 ≤ limits.minLength) wide).mpr
    ((parse_initial ..).mpr ok)) active

end RCompress.Deflate.Reprice
