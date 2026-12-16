import RCompress.Formats.Zstd.Reverse.ChoiceTradeoffs
import RCompress.Formats.Zstd.Reverse.CommandBudget

namespace RCompress.Zstd.Backward.Floor
open LZ RCompress.Zstd.Quotient RCompress.Zstd.Seq RCompress.Wire Search

theorem zeroWidths :
    (List.range 16).all fun n => decide ((Band.selected litBands n).width = 0 ∧
      (Band.selected matchBands n).width = 0) := by decide +kernel

theorem single_cost {q : Sequence} (a : q.literals ≤ 15) (b : q.length ≤ 15)
    (c : q.offset ≤ 18) : sectionSize (tally [q]) = 5 := by
  have free (n : Nat) (h : n ≤ 15) := of_decide_eq_true
    (List.all_eq_true.mp zeroWidths n (List.mem_range.mpr (by omega)))
  have log : q.offset.log2 < 5 := by
    by_cases none : q.offset = 0
    · rw [none];decide
    · exact (Nat.log2_lt none).mpr (by omega)
  have eq : (tally [q]).bits = extra q := (Nat.add_zero _).trans (Nat.add_zero _)
  rw [sectionSize,count_eq,eq,extra,(free _ a).1,(free _ b).2]
  simp only [List.length_singleton,Nat.one_ne_zero,ite_false,show amount 1 = 1 by decide]
  omega

theorem one {qs : List Sequence} {r t : Repeats} {pool v : Bytes}
    (ok : Executes (Group.ctx .rfc) r [] pool qs v t)
    (short : v.length ≤ 15) (single : qs.length = 1) :
    (Group.pack qs).length = 5 := by
  have wire := (Group.section_ok false none ok (by omega)).2.2.2.2
  rw [← size_eq (qs := qs) wire]
  obtain ⟨q,rfl⟩ := List.length_eq_one_iff.mp single
  cases ok with
  | @next _ _ lits _ _ _ copy _ _ _ _ lit step _ len legal _ =>
    have hi := legal.2.1
    simp only [Group.ctx,List.nil_append] at hi
    simp only [List.length_append] at short
    have off := step.values
    apply single_cost <;> omega

variable {ts : List Token} {v : Bytes} {vs : List Nat} {r t : Repeats}

theorem trace (legal : Expands Group.limits [] ts v)
    (ok : Realizes r (asks 0 ts) vs t) (small : v.length ≤ 131072) :
    Executes (Group.ctx .rfc) r [] (Group.pool ts)
      (retag (Group.groups 0 ts) vs) v t := by
  have src : Expands Group.limits [] (tokens (fill ts vs)) v := by rw [tokens_fill];exact legal
  have exec := projection src (recover_path ok).1 .rfc [] small
  rw [tagged,tokens_fill,(recover_path ok).2] at exec
  exact exec

theorem size (ok : Realizes r (asks 0 ts) vs t) :
    (retag (Group.groups 0 ts) vs).length = Joined.count ts := by
  have eq := count (fill ts vs) 0
  rw [tagged,tokens_fill,(recover_path ok).2] at eq
  exact eq

theorem stable (legal : Expands Group.limits [] ts v)
    (ok : Realizes r (asks 0 ts) vs t) (short : v.length ≤ 15) (few : Joined.count ts ≤ 1) :
    (serialize ts vs).length = (Joined.Stored.body ts).length := by
  rw [serialize,Joined.Stored.body,List.length_append,List.length_append]
  by_cases none : Joined.count ts = 0
  · have empty := List.eq_nil_of_length_eq_zero ((Joined.count_eq ts 0).trans none)
    rw [empty];rfl
  have exactCount : Joined.count ts = 1 := by omega
  have new := one (trace legal ok (by omega)) short ((size ok).trans exactCount)
  have base := one (trace legal (Search.Compare.spell legal r 0) (by omega)) short
    ((size (Search.Compare.spell legal r 0)).trans exactCount)
  rw [Search.Compare.identity] at base
  rw [base,new]

end RCompress.Zstd.Backward.Floor
