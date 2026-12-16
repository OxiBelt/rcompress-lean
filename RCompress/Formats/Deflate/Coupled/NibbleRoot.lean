import RCompress.Formats.Deflate.Coupled.NibbleDecision

namespace RCompress.Deflate.Coupled.Nibble.Probe
open Wire

variable {p : Plan} {i j : Index} {a b c : Window}

theorem secondForced (ok : p.exact) (tw : Twin i a b) (diff : p.root ≠ i) :
    ∃ f, p.node a = .next i f := by
  have same : p.node b = p.node a := by rw [Plan.node,Plan.node,tw.2 p.root diff]
  have neq : (p.node a).answer (observe a) ≠ (p.node a).answer (observe b) := by
    rw [ok a,← same,ok b]
    exact fun e => tw.1 (Fin.ext e)
  cases h : p.node a with
  | done =>
    rw [h,Decision.answer,Decision.answer] at neq
    contradiction
  | next k f =>
    by_cases eq : k = i
    · subst k;exact ⟨f,rfl⟩
    rw [h,Decision.answer,Decision.answer,tw.2 k eq] at neq
    contradiction

theorem fork (ok : p.exact) (x : Twin i a b) (y : Twin j a c) (ne : i ≠ j) :
    p.root = i ∨ p.root = j := by
  by_cases li : p.root = i
  · exact .inl li
  by_cases rj : p.root = j
  · exact .inr rj
  obtain ⟨f,h⟩ := secondForced ok x li
  obtain ⟨g,k⟩ := secondForced ok y rj
  rw [h] at k
  cases k
  contradiction

theorem uniqueRoot (ok : p.exact) : p.root = 8 := by
  have right : Twin 8 150 151 := by unfold Twin;decide +kernel
  have endPair : Twin 9 150 154 := by unfold Twin;decide +kernel
  have left := fork ok seven eight (by decide)
  have other := fork ok right endPair (by decide)
  rcases left with s|s
  · rw [s] at other
    exact False.elim ((by decide : ¬ ((7 : Index) = 8 ∨ 7 = (9 : Index))) other)
  · exact s

theorem worst (ok : p.exact) : p.cost 11 = 2 := by
  obtain ⟨f,h⟩ := secondForced ok seven (by rw [uniqueRoot ok];decide)
  rw [Plan.cost,h]
  rfl

end RCompress.Deflate.Coupled.Nibble.Probe
