import RCompress.Core.Tail

namespace RCompress.Wire

structure Action (σ α : Type) where
  next : σ
  emit : Option α

structure Machine (σ α : Type) where
  done : σ → Bool
  read : σ → Reader (Action σ α)
  takes : σ → Action σ α → Bits → Prop
  bound : σ → Nat
  exact : ∀ s, Exact (read s) (takes s)
  sized : ∀ {s a front}, takes s a front →
    done s = false ∧ 0 < front.length ∧ front.length ≤ bound s

namespace Machine

variable {σ α : Type}

inductive Trace (m : Machine σ α) : σ → Bits → List α → Prop where
  | stop {s} : m.done s = true → Trace m s [] []
  | push {s a head tail xs} : m.takes s a head → Trace m a.next tail xs →
      Trace m s (head++tail) (a.emit.toList++xs)

structure Batch (σ α : Type) where
  state : σ
  rest : Bits
  output : List α

def Batch.prepend (before : List α) (r : Batch σ α) := {r with output := before++r.output}

variable {m : Machine σ α} {s : σ} {bs rest head : Bits} {a : Action σ α} {out : List α}

theorem shrink (hit : m.read s bs = some (a,rest)) : rest.length < bs.length := by
  obtain ⟨front,ok,rfl⟩ := (m.exact s ..).mp hit
  have := (m.sized ok).2.1
  rw [List.length_append];omega

theorem terminal (halt : m.done s = true) (bs : Bits) : m.read s bs = none := by
  cases hit : m.read s bs with
  | none => rfl
  | some v =>
    obtain ⟨a,r⟩ := v
    obtain ⟨_,ok,_⟩ := (m.exact s ..).mp hit
    rw [(m.sized ok).1] at halt;contradiction

theorem read_extend (hit : m.read s bs = some (a,rest)) (tail : Bits) :
    m.read s (bs++tail) = some (a,rest++tail) := by
  obtain ⟨front,ok,rfl⟩ := (m.exact s ..).mp hit
  exact (m.exact s ..).mpr ⟨_,ok,List.append_assoc ..⟩

theorem fresh (stall : m.read s bs = none) {tail : Bits}
    (hit : m.read s (bs++tail) = some (a,rest)) : rest.length < tail.length := by
  obtain ⟨front,ok,eq⟩ := (m.exact s ..).mp hit
  have len := congrArg List.length eq
  simp only [List.length_append] at len
  by_cases le : front.length ≤ bs.length
  · have preEq := congrArg (List.take front.length) eq
    rw [List.take_append_of_le_length le,List.take_left] at preEq
    have same : bs = front ++ bs.drop front.length := by
      have := List.take_append_drop front.length bs
      rwa [preEq,eq_comm] at this
    have late := (m.exact s ..).mpr ⟨_,ok,same⟩
    rw [stall] at late;contradiction
  omega

theorem blocked (stall : m.read s bs = none) (full : m.bound s ≤ bs.length) (tail : Bits) :
    m.read s (bs++tail) = none := by
  cases hit : m.read s (bs++tail) with
  | none => rfl
  | some v =>
    obtain ⟨a,r⟩ := v
    have progress := fresh stall hit
    obtain ⟨front,ok,eq⟩ := (m.exact s ..).mp hit
    have := (m.sized ok).2.2
    have len := congrArg List.length eq
    simp only [List.length_append] at len
    omega

end Machine
end RCompress.Wire
