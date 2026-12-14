import RCompress.Formats.Brotli.AddressSound

namespace RCompress.Brotli.Resize
open Wire

variable {e : Environment} {c : Coding} {s : Categories} {h out : History}
  {k : Nat} {bits : Bits} {ss : List Site}

/-- Recover the exact maximum from every finite derivation. The
    measured execution cannot lose a silent command, since a stalled
    first step contradicts completeness of the unmeasured parser. -/
theorem Traced.read (tr : Traced e c s h k out bits ss) (rest : Bits) (v : Nat) :
    audit e c s h k (bits ++ rest) v = some ⟨out,rest,max v (bound ss)⟩ := by
  induction tr generalizing v with
  | endBlock ok => rw [audit];simp [ok,bound]
  | @command s h k op a next finalState b tail pos cmd valid sem room later ih =>
    have first := Grammar.run_append _ cmd (b ++ rest)
    have issued := (issue_iff (insertion_gate first).1).mpr ⟨sem,room⟩
    have moves : progress h.bytes.size next.bytes.size s op.categories
        (a ++ (b ++ rest)) (b ++ rest) = true := by
      apply Classical.byContradiction
      intro stuck
      have runOk := (Body.command pos cmd valid sem room later.erase).complete rest
      rw [List.append_assoc,run,runWith] at runOk
      simp only [Nat.ne_of_gt pos,↓reduceIte] at runOk
      split at runOk
      next => contradiction
      next q r eq =>
        rw [first] at eq
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
        simp [valid,handoff,issued,stuck] at runOk
    rw [List.append_assoc,audit]
    simp only [Nat.ne_of_gt pos,↓reduceIte]
    split
    next none => rw [first] at none; contradiction
    next q r eq =>
      rw [first] at eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
      simp only [valid,↓reduceIte,handoff,issued,moves,ih,append,account,Nat.max_assoc]

end RCompress.Brotli.Resize
