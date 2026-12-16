import RCompress.Formats.Zstd.Joint.PrefixShape

namespace RCompress.Zstd.Joined.Stored.Compact.Context
open LZ

def zeros (n : Nat) : Bytes := List.replicate n 0

def Run (m : Nat) (ts : List Token) (n : Nat) :=
  Expands Group.limits (zeros m) ts (zeros n)

theorem plus (m n : Nat) : zeros (m+n) = zeros m ++ zeros n := by
  induction m with
  | zero => simp [zeros]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [zeros,List.replicate_succ] at ih ⊢
    rw [ih,List.cons_append]

theorem connect {h a b : Bytes} {ts us : List Token} (first : Expands Group.limits h ts a)
    (rest : Expands Group.limits (h++a) us b) :
    Expands Group.limits h (ts++us) (a++b) := by
  induction first with
  | nil => simpa using rest
  | cons head tail ih =>
    rw [List.cons_append,List.append_assoc]
    exact .cons head (ih (by simpa using rest))

theorem thenRun {m x y : Nat} {ts us : List Token} (a : Run m ts x) (b : Run (m+x) us y) :
    Run m (ts++us) (x+y) := by
  rw [Run,plus] at b
  rw [Run,plus]
  exact connect a b

def ls (n : Nat) := List.replicate n (Token.lit 0)

theorem literals (m n : Nat) : Run m (ls n) n := by
  simpa only [Run,ls,zeros,List.map_replicate] using LZ.literals Group.limits (zeros m) (zeros n)

theorem copy {n m : Nat} (available : 0 < m) (short : 3 ≤ n) (long : n ≤ 131072) :
    Run m [.copy 1 n] n := by
  have legal : Step Group.limits (zeros m) (.copy 1 n) (zeros n) := by
    refine ⟨⟨by decide,by omega,short,long⟩,by simp [zeros],by decide,
      by simpa [zeros],?_⟩
    intro j ok
    rw [← plus]
    simp only [zeros,List.length_replicate,List.getElem?_replicate] at ok ⊢
    rw [ite_eq_left ok,ite_eq_left (by omega : m-1+j < m+n)]
  simpa [Run] using Expands.cons legal (.nil _)

def cs (n : Nat) := List.replicate n (Token.copy 1 3)

theorem copies (k : Nat) {m : Nat} (available : 0 < m) : Run m (cs k) (3*k) := by
  induction k generalizing m with
  | zero => exact .nil _
  | succ k ih =>
    rw [cs,List.replicate_succ,← cs,Nat.mul_succ,Nat.add_comm]
    exact thenRun (copy available (Nat.le_refl 3) (by decide)) (ih (by omega))

theorem more_lits (x : Totals) (n : Nat) :
    (ls n).foldl advance x = ⟨x.lit+n,x.seq,x.run+n⟩ := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [ls,List.replicate_succ,← ls,List.foldl_cons,ih,advance]
    simp only [Totals.mk.injEq,true_and];omega

theorem more_copies (l c k : Nat) :
    (cs k).foldl advance ⟨l,c,0⟩ = ⟨l,c+k,0⟩ := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    rw [cs,List.replicate_succ,← cs,List.foldl_cons,advance,ih]
    simp only [Totals.mk.injEq,true_and,and_true];omega

def witness (i : Nat) (z : Totals) :=
  if z.seq = 0 then ls i
  else
    let earlier := z.lit-z.run
    let regular := z.seq-1
    ((ls earlier ++ [Token.copy 1 (i-z.lit-3*regular)]) ++ cs regular) ++ ls z.run

theorem full {i : Nat} {z : Totals} (allowed : Feasible i z) (bounded : i ≤ 131072) :
    Expands Group.limits [] (witness i z) (zeros i) ∧ shape (witness i z) = z := by
  rcases z with ⟨l,c,p⟩
  rcases allowed with eq|live
  · cases eq
    rw [witness,ite_eq_left rfl]
    exact ⟨literals 0 _,by simp [shape,more_lits]⟩
  change Active i l c p at live
  unfold Active at live
  let n := i-l-3*(c-1)
  have long : 3 ≤ n := by unfold n;omega
  have lengths : l-p+n+3*(c-1)+p = i := by unfold n;omega
  have init := literals 0 (l-p)
  have first := copy (m := 0+(l-p)) (by omega) long (by omega)
  have rest := copies (c-1) (m := 0+(l-p+n)) (by omega)
  have valid := thenRun (thenRun (thenRun init first) rest) (literals _ p)
  rw [lengths] at valid
  simp only [witness,show c ≠ 0 by omega,ite_false]
  refine ⟨valid,?_⟩
  rw [shape,List.foldl_append,List.foldl_append,List.foldl_append,
    more_lits,List.foldl_cons,List.foldl_nil,advance,more_copies,more_lits]
  simp only [Totals.mk.injEq]
  omega

theorem iff_shape {i : Nat} (small : i ≤ 131072) (z : Totals) :
    Feasible i z ↔ ∃ ts, Expands Group.limits [] ts (zeros i) ∧ shape ts = z := by
  refine ⟨fun ok => ⟨_,full ok small⟩,?_⟩
  rintro ⟨ts,legal,rfl⟩
  simpa only [zeros,List.length_replicate] using required legal

end RCompress.Zstd.Joined.Stored.Compact.Context
