import RCompress.Cost.HoleBound
import RCompress.Spec.BoundSimple

namespace RCompress.Brotli.Write.Hole
open PrefixCode Run Wire

variable {c : Code} {xs : Bits} {b : Book}

theorem impossible (read : (simple 256).run xs = some (c,[]))
    (live : ∀ i ∈ events, b.Agrees c i) : False := by
  rw [simple,Grammar.run_bind,Grammar.run_field] at read
  obtain ⟨⟨k,rest⟩,header,next⟩ := Option.bind_eq_some_iff.mp read
  have low := (readLow_iff.mp header).1
  dsimp only at next
  rw [Grammar.run_bind] at next
  obtain ⟨⟨ids,_⟩,fields,done⟩ := Option.bind_eq_some_iff.mp next
  have eq := (readFields_iff.mp fields).1
  have enough : 1 ≤ ids.length ∧ ids.length ≤ 4 := by omega
  have absent {skew : Bool} (h : simpleBook 256 ids skew = some c) : False := by
    have sub : [1,2,3,4,5] ⊆ ids :=
      fun i hit => (Bounded.used_ids enough h i).mp (live i (List.mem_append_left [5] hit)).1
    have size : 5 ≤ ids.length :=
      (show [1,2,3,4,5].Nodup by decide).length_le_of_subset sub
    omega
  dsimp only at done
  split at done <;> rw [Grammar.run_bind] at done <;>
    obtain ⟨⟨_,_⟩,_,good⟩ := Option.bind_eq_some_iff.mp done <;>
    exact absent (require_iff.mp good).1

/-- Every minimum has an active zero, even though no event is zero. -/
theorem necessary (read : (prefixCode 256).accepts c b.bits)
    (live : ∀ i ∈ events, b.Agrees c i) :
    33 ≤ Train.price b events ∧ (Train.price b events < 38 → c.Active 0) ∧
    14 ≤ Train.cost b events ∧ (c.Active 0 → 15 ≤ Train.cost b events) := by
  have hit := (prefixCode 256).run_append read []
  rw [List.append_nil,prefixCode,Grammar.run_bind,Grammar.run_field] at hit
  obtain ⟨⟨s,data⟩,header,more⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨small,wire⟩ := readLow_iff.mp header
  dsimp only at more
  split at more
  · exact False.elim (impossible more live)
  next complexCase =>
    have inRange : s ∈ Aux.skips := by simp [Aux.skips];omega
    rw [complex,Grammar.run_bind] at more
    obtain ⟨⟨code,part⟩,head,body⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨es,valid,limit,built,rfl⟩ := length_inverse head
    dsimp only at body
    rw [Grammar.run_bind] at body
    obtain ⟨⟨ws,tail⟩,got,done⟩ := Option.bind_eq_some_iff.mp body
    obtain ⟨main,rfl⟩ := require done
    obtain ⟨fit,_,rfl⟩ := complete_inv main
    have words : Aux.Canonical (.regular (fastBook .shorterFirst ws fit)) ws :=
      fun _ => ⟨Iff.rfl,rfl⟩
    obtain ⟨bill,paid⟩ := Train.regular_bill words live
    obtain ⟨_,ops,t,ok,on,rfl⟩ := inverse got
    have le := strict inRange (by omega : s+es.length ≤ 18) (fun i m => Nat.lt_succ_of_le (limit _ m))
      built on fit ok paid (Aux.lengths_stop got).1
    rw [required,witness,List.append_assoc] at le
    rw [List.append_nil] at wire
    rw [Train.price,bill,wire]
    obtain ⟨energy,higher,_⟩ := lower paid (Aux.lengths_stop got).1
    change _ ∧ (_ → 0 < width ws 0) ∧ _ ∧ (0 < width ws 0 → _)
    split at le <;> omega

end RCompress.Brotli.Write.Hole
