import RCompress.Formats.Brotli.Staged.StageMaps

namespace RCompress.Brotli.Staged
open Wire Wire.Script

variable {flag : Bool} {n : Nat} {p : Distances}

def bookset (p : Distances) (n : Nat) :=
  repeated (ask .book (checked (prefixCode p.alphabet) (distanceBookOK p))) [] n

def guarded (p : Distances) (n : Nat) :=
  checked (Grammar.many (prefixCode p.alphabet) n) (fun xs => xs.all (distanceBookOK p))

theorem groupOK (physical : p.Physical)
    (pos : 0 < p.cutoff 63) (valid : p.cutoff 63 ≤ Limit.maximum flag)
    (small : p.alphabet ≤ 1128) :
    Models (width flag) n (bookset p n) (guarded p n) := by
  have all := (distances physical pos valid small).many n
  rw [Nat.one_mul] at all
  exact all.congr (distribute _ _ _)

theorem finish {α : Type} (physical : p.Physical)
    (pos : 0 < p.cutoff 63) (valid : p.cutoff 63 ≤ Limit.maximum flag)
    (small : p.alphabet ≤ 1128) (result : List Code → α) :
    Models (width flag) n
      (do let xs ← bookset p n; pure (result xs))
      (do let xs ← Grammar.many (prefixCode p.alphabet) n
          if xs.all (distanceBookOK p) then return result xs else Grammar.reject) := by
  have model := (groupOK (n := n) physical pos valid small).bind (m := 0)
    (f := fun xs => pure (result xs)) (h := fun xs => pure (result xs))
    (fun _ _ _ => pure_ok _)
  rw [Nat.zero_add] at model
  apply model.congr
  intro bs
  rw [Grammar.run_bind,guarded,checked_run,Grammar.run_bind]
  cases (Grammar.many (prefixCode p.alphabet) n).run bs with
  | none => rfl
  | some pair =>
    obtain ⟨xs,r⟩ := pair
    dsimp only [Option.bind_some]
    split <;> rfl

end RCompress.Brotli.Staged
