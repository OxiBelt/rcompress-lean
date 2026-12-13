import RCompress.Spec.RawTail

namespace RCompress.Brotli.Raw
open Wire Resume

variable {keep : Bool} {e : Environment} {h : History} {last : Bool} {n k : Nat}
  {pad : Bits} {xs : Bytes}

theorem short (safe : (pending keep e h last n).demand ≤ k) (small : pad.length < 8)
    (clean : valid pad) (ok : Settled k ⟨pending keep e h last n,form pad xs⟩) : xs.length < n := by
  apply Nat.lt_of_not_ge
  intro enough
  have read := readRaw keep e h last n xs small
  rw [ite_eq_left ⟨clean,enough⟩] at read
  obtain ⟨_,step,join⟩ := (read_iff
    (Cursor.aligned ⟨pending keep e h last n,form pad xs⟩)).mp read
  have same := (ok _ _ _ step join (Nat.le_trans (cap ..) safe)).1
  have eq := congrArg Stage.rank same
  rw [after_rank] at eq
  contradiction

theorem arrived (k : Nat) (keep : Bool) (e : Environment) (h : History) (last : Bool)
    {n : Nat} (pos : 0 < n) : Settled k ⟨pending keep e h last n,[]⟩ := by
  have got := readRaw keep e h last n [] (pad := []) (by decide)
  rw [ite_eq_right (by simp;omega : ¬ (valid [] ∧ n ≤ ([] : Bytes).length))] at got
  have eq := pump_none (k := k) got
  have fixed := pump_settled k (pending keep e h last n) (form [] [])
  rw [eq] at fixed;exact fixed

structure Safe (k : Nat) (f : Cursor) : Prop where
  fit : f.stage.demand ≤ k
  normal : Settled k f

theorem Safe.next {f : Cursor} (ok : Safe k f) (xs : Bytes) : Safe k (f.feed k xs) :=
  ⟨(pump_safe _ _ _ ok.fit).1,pump_settled _ _ _⟩

theorem Safe.none {f : Cursor} (ok : Safe k f) : future k f [] = f.finish := by
  rw [future,Cursor.feed,unpack_nil,List.append_nil,ok.normal.id]

theorem Safe.prefix (old : Safe k ⟨pending keep e h last n,form pad xs⟩)
    (small : pad.length < 8) (clean : valid pad) :
    Safe k ⟨pending keep e (put keep h xs) last (n-xs.length),[]⟩ ∧
    ∀ input, future k ⟨pending keep e h last n,form pad xs⟩ input =
      future k ⟨pending keep e (put keep h xs) last (n-xs.length),[]⟩ input := by
  have less := short (xs := xs) old.fit small clean old.normal
  exact ⟨⟨by dsimp;rw [demand _ _ _ _ _ _ (Nat.le_of_lt less)];exact old.fit,
    arrived _ _ _ _ _ (by omega)⟩,resume old.fit small clean (Nat.le_of_lt less)⟩

end RCompress.Brotli.Raw
