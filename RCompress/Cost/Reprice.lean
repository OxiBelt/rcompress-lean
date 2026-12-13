import RCompress.Oracle.DynamicBody
import RCompress.Cost.HeaderRefit

namespace RCompress.Deflate.Reprice
open LZ RCompress.Deflate.Dynamic Wire

variable {h xs : Bytes} {t : Task h xs}

theorem cmd_cap (ts : List Token) : (coder.encode (Training.train ts)).length ≤ 4523 := by
  have c := Training.counts ts
  have l := Training.legal ts
  obtain ⟨z,mem,_,eq⟩ := Describe.Refit.initial c l
  apply Nat.le_trans (Describe.Refit.bracket false 8 c l).2
  rw [← eq]
  exact Describe.Refit.initial_bound c (Describe.Refit.start_valid mem)

theorem initial_bits (s : State t) : s.score ≤ s.header.length + 15*xs.length + 18 := by
  have endCode : (s.book.ll.word 256).length ≤ 15 := Training.word_limit s.book.left _
  rw [literal_size] at endCode
  rw [State.score,size_eq _ s.ready,payload s.ready 0]
  have := ceiling (t.valid s.here) s.ready 0
  omega

theorem total_bound (slots depth : Nat) (actions : List Policy) (h xs : Bytes) :
    (raw slots depth actions h xs).length ≤ (15*xs.length + 4548)/8 := by
  let s := first h xs slots depth
  let winner := search coder (indexed h xs slots depth) s actions
  change winner.raw.length ≤ _
  rw [winner.correct.2]
  have cheap : winner.score ≤ s.score := search_bound ..
  have le := initial_bits s
  have small : s.header.length ≤ 4523 := cmd_cap s.tokens
  omega

def rowTrials (t : Task h xs) (b : Books) (z : Nat) (i : Nat) :=
  (Bellman.menu t.graph (separate b z).distanceCost i).length

def relaxations (t : Task h xs) (b : Books) (z : Nat) :=
  ((List.range t.graph.input.size).map (rowTrials t b z)).sum

theorem per_row (t : Task h xs) (b : Books) (z i : Nat) : rowTrials t b z i ≤ 257 := by
  have le := Graph.ranked_bound t.graph (separate b z).distanceCost i
  rw [t.profile] at le
  simp only [cap,minimum,limits] at le
  simp only [rowTrials,Bellman.menu,List.length_cons]
  omega

theorem total_trials (t : Task h xs) (b : Books) (z : Nat) :
    relaxations t b z ≤ 257*(h.length + xs.length) := by
  have := Describe.map_total (rowTrials t b z) (List.range t.graph.input.size)
    257 (fun i _ => per_row ..)
  simpa [relaxations,t.data] using this

theorem rows (t : Task h xs) (b : Books) (z : Nat) :
    (Bellman.build (solve t.graph t.profile b z)).size = h.length + xs.length + 1 := by
  rw [(Bellman.certified _).1,t.data];simp

end RCompress.Deflate.Reprice
