import RCompress.Cost.HintWork

namespace RCompress.Container.Access.Cache

def Ready (s : Region) (c : Bytes) := c.length ≤ 38 ∧ c = s.bytes.take c.length

def load (s : Region) (c : Bytes) := (s.advance c.length).sample (38-c.length)

def fill (s : Region) (c : Bytes) := c++load s c

variable {s : Region} {c : Bytes}

theorem initial (s : Region) : Ready s [] := ⟨by decide,rfl⟩

theorem carried (ok : Ready s c) : fill s c = s.sample 38 := by
  have le := ok.1
  rw [fill,load,Region.sample_eq,Region.drop_eq,Region.sample_eq]
  conv => lhs;arg 1;rw [ok.2]
  rw [← List.take_add,Nat.add_sub_cancel' le]

theorem charge (ok : Ready s c) : c.length + (load s c).length = min 38 s.count := by
  have eq := congrArg List.length (carried ok)
  rw [fill,List.length_append,Region.sample_eq,List.length_take,Region.count_eq] at eq
  exact eq

theorem later (ok : Ready s c) (n : Nat) :
    Ready (s.advance n) ((fill s c).drop n) := by
  rw [Ready,carried ok,Region.sample_eq,Region.drop_eq,List.drop_take]
  exact ⟨by rw [List.length_take];omega,by rw [List.length_take,← List.take_take,List.take_length]⟩

def read (available : Nat) (input : Bytes) : Option (Nat × Nat) := do
  let ((amount,n),used,_) ← hint.run input
  if used ≤ n ∧ 5 ≤ n ∧ n ≤ 617 ∧ n ≤ available then return (amount,n) else none

theorem restore (ok : Ready s c) : read s.count (fill s c) = quoteEntry s := by
  rw [carried ok,read,quoteEntry,Region.probe]
  cases hint.run (s.sample 38) with
  | none => rfl
  | some value => rcases value with ⟨⟨_,_⟩,_,_⟩;rfl

end RCompress.Container.Access.Cache
