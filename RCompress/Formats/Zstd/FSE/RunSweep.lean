import RCompress.Cost.RunMenu

namespace RCompress.Zstd.FSE.Fields
open Wire

def sweep (n : Nat) : Bytes → Nat × Bytes
  | [] => (n,[])
  | x::xs => if x = 255 then sweep (n+1) xs else (n,x::xs)

theorem splitFF (n : Nat) (xs : Bytes) :
    ∃ k tail, xs = List.replicate k 255 ++ tail ∧ tail.head? ≠ some 255 ∧
      sweep n xs = (n+k,tail) := by
  induction xs generalizing n with
  | nil => exact ⟨0,[],rfl,by decide,rfl⟩
  | cons x xs ih =>
    rw [sweep];split
    next equal =>
      subst x
      obtain ⟨k,r,eq,no,seen⟩ := ih (n+1)
      exact ⟨k+1,r,by rw [List.replicate_succ,List.cons_append,← eq],no,by rw [seen];congr 1;omega⟩
    next other => exact ⟨0,_,rfl,by simpa,rfl⟩

def prefixBytes (c : FieldCursor) : Nat × FieldCursor :=
  if c.word.data+1 = 2^c.word.size then
    let (k,bs) := sweep 0 c.rest
    (k,{c with rest := bs})
  else (0,c)

def skipOnce (extra : Nat) (c : FieldCursor) :=
  let (k,d) := prefixBytes c
  scalar (extra + 12*k) d

theorem many (r : Reservoir) (valid : r.Valid) (short : r.size ≤ 7)
    (high : r.data+1 = 2^r.size) (k : Nat) (xs : Bytes) (extra : Nat) :
    scalar extra ⟨r,List.replicate k 255++xs,valid,short⟩ =
      scalar (extra+12*k) ⟨r,xs,valid,short⟩ := by
  induction k generalizing extra with
  | zero => rfl
  | succ n ih =>
    have hit : burst ⟨r,List.replicate n.succ 255++xs,valid,short⟩ =
        some ⟨r,List.replicate n 255++xs,valid,short⟩ := by
      simp [burst,high,List.replicate_succ]
    rw [through 4 (covers hit).1,ih,show extra+3*4+12*n = extra+12*n.succ by omega]

theorem skipOnce_eq (extra : Nat) (c : FieldCursor) : skipOnce extra c = skip extra c := by
  rw [skip_eq,skipOnce,prefixBytes]
  by_cases high : c.word.data+1 = 2^c.word.size
  · rw [ite_eq_left high]
    obtain ⟨r,xs,valid,short⟩ := c
    obtain ⟨k,t,eq,_,scan⟩ := splitFF 0 xs
    dsimp only
    rw [scan,Nat.zero_add]
    subst xs
    exact (many r valid short high k t extra).symm
  · rw [ite_eq_right high];rfl

theorem firstFailure (r : Reservoir) (valid : r.Valid) (short : r.size ≤ 7)
    (xs : Bytes) (no : xs.head? ≠ some 255) :
    burst ⟨r,xs,valid,short⟩ = none := by
  cases xs <;> simp_all [burst]

theorem accounting (c : FieldCursor) :
    let (n,d) := prefixBytes c
    n = potential c ∧ burst d = none ∧
      visits d = (count c).single ∧ n+visits d = (count c).iterations := by
  have eq := (counted c).1
  have rate := saving c
  dsimp only [Tally.iterations] at rate
  rw [prefixBytes]
  by_cases full : c.word.data+1 = 2^c.word.size
  · rw [ite_eq_left full]
    obtain ⟨r,xs,valid,short⟩ := c
    obtain ⟨n,tail,shape,diff,scan⟩ := splitFF 0 xs
    dsimp only
    rw [scan,Nat.zero_add]
    have noneAt := firstFailure r valid short tail diff
    have empty := unavailable.mp noneAt
    have all := blockRun r valid short full n tail
    have tailHits := (counted (FieldCursor.mk r tail valid short)).1
    have inner := saving (FieldCursor.mk r tail valid short)
    subst xs
    simp only [Tally.iterations] at all inner ⊢
    rw [all] at eq rate ⊢
    dsimp only at eq rate ⊢
    refine ⟨by omega,noneAt,by omega,by omega⟩
  · rw [ite_eq_right full]
    have noneAt : burst c = none := by rw [burst,ite_eq_right full]
    have empty := unavailable.mp noneAt
    dsimp only [Tally.iterations]
    exact ⟨empty.symm,noneAt,by omega,by omega⟩

/-- Use the single prefix check in downstream compiled readers. -/
@[csimp] theorem oneSweep : skip = skipOnce := by
  funext amount c;exact (skipOnce_eq amount c).symm

end RCompress.Zstd.FSE.Fields
