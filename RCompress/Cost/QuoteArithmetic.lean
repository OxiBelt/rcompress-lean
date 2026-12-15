import RCompress.Cost.ExpansionCount
import RCompress.Algorithms.ArithmeticQuote
import RCompress.Cost.SevenOptions

namespace RCompress.Deflate.Describe.Number

variable {p : Prices} {w n : Nat} {seed : Bool} {q : Quote}

theorem emission (small : w < 16) (got : quote p w seed n = some q) :
    q.commands.length ≤ n ∧ n ≤ 138*q.commands.length ∧
      q.price = bill p w (tally q.commands) := by
  obtain ⟨c,hit,rfl⟩ := Option.map_eq_some_iff.mp got
  have ok := sound hit
  have eq := (construct small ok rfl).2
  have len := size small ok
  simp only [len]
  exact ⟨(compressed ok).1,(compressed ok).2,by rw [render,eq]⟩

theorem no_work {p : Prices} {w n : Nat} (live : Range p w n) (done : skip p n) (seed : Bool) :
    rate p w seed n = some (height n * (p 18+7)) := by
  rw [rate,immediate seed live done,Option.map_some,pure_cost]

theorem attained {p : Prices} {w n : Nat} {seed : Bool} {v : Nat} (small : w < 16)
    (cheap : p 18 ≤ 7) (hit : rate p w seed n = some v) :
    ∃ z, quote p w seed n = some z ∧ z.price = v ∧
      Plan p (prior w seed) (List.replicate n w) z.commands ∧
      ∀ rs, Plan p (prior w seed) (List.replicate n w) rs → v ≤ cost p rs := by
  obtain ⟨c,mem,rfl⟩ := Option.map_eq_some_iff.mp hit
  have exact := exact_quote small cheap seed n
  have pick : quote p w seed n = some ⟨bill p w c,render w n c⟩ :=
    Option.map_eq_some_iff.mpr ⟨_,mem,rfl⟩
  refine ⟨_,pick,rfl,(exact.sound _ pick).1,?_⟩
  intro rs path
  obtain ⟨v,e,le⟩ := exact.cover _ path
  rw [pick] at e
  cases e
  exact le

end RCompress.Deflate.Describe.Number
