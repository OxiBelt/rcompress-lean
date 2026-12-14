import RCompress.Algorithms.PadMenu

namespace RCompress.Deflate.Splice.Pad
open Wire Align

variable {p cap : Nat} {h : Bits} {m : Method} {a : Action}

theorem ten_size (p : Nat) : ten.span p = 10 := rfl

theorem fixedPrefix (p : Nat) (xs : List Piece) (short : h.length < 8) :
    (before p (ten::xs)).take h.length = (ten.bits 0 false).take h.length := by
  rw [before,List.take_append_of_le_length (by rw [Piece.size,ten_size];omega)]
  rfl

theorem enabled (candidate : m ∈ options p cap) :
    (code p h m).length ≤ cap ∧ endAt p (code p h m)%8 = 0 := by
  rw [options] at candidate
  split at candidate
  next aligned =>
    rw [List.mem_singleton] at candidate
    subst m
    exact ⟨Nat.zero_le _,aligned⟩
  next =>
    split at candidate
    next => contradiction
    next room =>
      rcases List.mem_append.mp candidate with basic|more
      · simp at basic
        rcases basic with rfl|rfl
        · refine ⟨by simp [code];omega,?_⟩
          rw [code,cons,empty,stored,Piece.span,padding,List.length_nil];omega
        · refine ⟨by simp [code];omega,?_⟩
          rw [code,endAt,generated,encode,List.length_append,encode,List.length_nil,Nat.add_zero]
          exact Filler.aligns ..
      · obtain ⟨next,hit,rfl⟩ := List.mem_map.mp more
        have ok : Align.select (p+10) (cap-1) = some next := by simpa using hit
        obtain ⟨_,cost,align⟩ := Align.member ok
        rw [code,List.length_cons,cons,ten_size]
        exact ⟨by omega,align⟩

theorem matching (pos : h.length = padding p) (ok : allows h m) :
    matchBits h (before p (code p h m)) := by
  have le : h.length < 8 := by rw [pos];exact Nat.mod_lt _ (by decide)
  cases m with
  | plain =>
    have e : h = [] := by simpa [allows] using ok
    rw [e];rfl
  | raw =>
    exact enough (givenRaw pos) (eq_of_beq ok)
  | fixed a =>
    rw [matchBits,code,fixedPrefix _ _ le]
    exact (eq_of_beq ok).symm
  | tree =>
    exact enough (givenDynamic p le) (eq_of_beq ok)

theorem sound (pos : h.length = padding p) (mem : m ∈ candidates p cap h) :
    Fits p cap h (code p h m) := by
  obtain ⟨candidate,tag⟩ := List.mem_filter.mp mem
  exact ⟨text ..,(enabled candidate).1,(enabled candidate).2,matching pos tag⟩

end RCompress.Deflate.Splice.Pad
