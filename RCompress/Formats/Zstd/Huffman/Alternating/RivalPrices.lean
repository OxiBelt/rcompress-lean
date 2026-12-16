import RCompress.Formats.Zstd.Huffman.Alternating.DirectBoundary

namespace RCompress.Zstd.Huffman.Alternating
open Wire FSE

inductive Method where
  | plain
  | normalized (d : Description)
  deriving Repr, BEq, DecidableEq

def Method.Rel (p : Method) (ws : List Nat) (raw : Bytes) :=
  match p with
  | .plain => Direct ws raw
  | .normalized d => Form d ws raw

def Method.price (p : Method) (ws : List Nat) :=
  match p with
  | .plain => if FitsDirect ws then some (bytesDirect ws) else none
  | .normalized d => quote d ws

def Method.send (p : Method) (ws : List Nat) :=
  match p with
  | .plain => if FitsDirect ws then some (directWeights ws) else none
  | .normalized d => render d ws

variable {p : Method} {ws : List Nat} {raw : Bytes}

theorem Method.valid (h : p.Rel ws raw) : WeightSpec ws raw := by
  cases p with
  | plain => exact Direct.valid h
  | normalized => exact Form.toWeights h

theorem Method.same (p : Method) (ws : List Nat) :
    p.price ws = (p.send ws).map List.length := by
  cases p with
  | plain =>
    rw [Method.price,Method.send]
    by_cases ok : FitsDirect ws
    · rw [ite_eq_left ok,ite_eq_left ok,Option.map_some,(direct ok).price.2]
    · simp [ok]
  | normalized => exact Alternating.price ..

theorem Method.produces (h : p.send ws = some raw) : p.Rel ws raw := by
  cases p with
  | plain =>
    rw [Method.send] at h
    split at h
    next ok => cases h;exact direct ok
    next => contradiction
  | normalized => exact (sound h).1

theorem Method.best (h : p.Rel ws raw) :
    ∃ m, p.price ws = some m ∧ m ≤ raw.length := by
  cases p with
  | plain =>
    obtain ⟨ok,len⟩ := Direct.price h
    rw [Method.price,ite_eq_left ok]
    exact ⟨_,rfl,Nat.le_of_eq len.symm⟩
  | normalized => exact quoted h

theorem allMethods (h : WeightSpec ws raw) :
    (Direct ws raw) ∨ ∃ d : Description, Form d ws raw := by
  cases h with
  | direct low head len => exact .inl ⟨_,_,_,low,head,len,rfl,rfl⟩
  | @compressed n tag head body d input size code amount desc payload =>
    obtain ⟨_,rfl⟩ := leField_iff.mp code
    subst n
    exact .inr ⟨d,head,body,desc,payload,size,rfl⟩

end RCompress.Zstd.Huffman.Alternating
