import RCompress.Formats.Zstd.Huffman.Alternating.TableMenu

namespace RCompress.Zstd.Huffman.Alternating
open Wire FSE

variable {d : Description} {ws : List Nat} {raw : Bytes} {n : Nat}

theorem price (d : Description) (ws : List Nat) :
    quote d ws = (render d ws).map List.length := by
  by_cases ok : Eligible d ws
  · obtain ⟨data,hit⟩ := hasData ok
    have equal := price_eq d.weights.length (supported ok) data hit
    have body : writeDuo (build d.log d.weights) ws = some data := hit
    simp only [quote,render,ite_eq_left ok,equal,compressedWeights,body,Option.bind_eq_bind,
      Option.bind_some,List.length_append]
    split <;> simp
  · simp [quote,render,ok]

theorem sound (h : render d ws = some raw) :
    Form d ws raw ∧ ∀ alt, Form d ws alt → raw.length ≤ alt.length := by
  rw [render] at h
  split at h
  next good => exact smallest good.1 good.2.2.1 h
  next => contradiction

theorem quoted (ok : Form d ws raw) :
    ∃ n, quote d ws = some n ∧ n ≤ raw.length := by
  obtain ⟨out,write,_,cheaper⟩ := repair ok
  rw [price,render,ite_eq_left (eligible ok),write]
  exact ⟨_,rfl,cheaper⟩

theorem extract (h : quote d ws = some n) :
    ∃ out, render d ws = some out ∧ Form d ws out ∧ out.length = n := by
  rw [price] at h
  obtain ⟨out,eq,len⟩ := Option.map_eq_some_iff.mp h
  exact ⟨out,eq,(sound eq).1,len⟩

theorem miss (d : Description) (ws : List Nat) :
    quote d ws = none ↔ ¬ ∃ raw, Form d ws raw := by
  constructor
  · rintro no ⟨_,h⟩
    obtain ⟨_,ok,_⟩ := quoted h
    rw [no] at ok
    contradiction
  · intro fail
    cases h : quote d ws with
    | none => rfl
    | some n =>
      obtain ⟨out,_,ok,_⟩ := extract h
      exact (fail ⟨out,ok⟩).elim

end RCompress.Zstd.Huffman.Alternating
