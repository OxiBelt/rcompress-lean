import RCompress.Formats.Brotli.ObserveSites
import RCompress.Formats.Brotli.AddressCoding

namespace RCompress.Brotli.Observe
open Wire Resize

variable {σ : Type} (push : σ → Site → σ)

variable {e : Environment} {c : Coding} {s : Categories} {h out : History}
  {k : Nat} {bits : Bits} {ss : List Site}

/-- Recover an arbitrary left fold from every finite derivation. The
    measured execution cannot lose a silent command, since a stalled
    first step contradicts completeness of the unmeasured parser. -/
theorem read (tr : Traced e c s h k out bits ss) (rest : Bits) (v : σ) :
    audit push e c s h k (bits ++ rest) v = some ⟨out,rest,ss.foldl push v⟩ := by
  induction tr generalizing v with
  | endBlock ok => rw [audit];simp [ok]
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
      simp only [valid,↓reduceIte,handoff,issued,moves,ih,event,List.foldl_append]

def coded (e : Environment) (h : History) (n : Nat) (bits : Bits) (v : σ) :
    Option (Sample σ) := do
  let ((s,c),rest) ← (coding e.large).run bits
  audit push e c s h n rest v

theorem forget (e : Environment) (h : History) (n : Nat) (bits : Bits) (v : σ) :
    (coded push e h n bits v).map Sample.forget = compressed e h n bits := by
  rw [coded,compressed,compressedWith]
  cases (coding e.large).run bits with
  | none => rfl
  | some value =>
    obtain ⟨⟨s,c⟩,r⟩ := value
    exact erase push e c s h n r v

theorem read_coded (yes : CompressedTrace e h k out bits ss) (rest : Bits) (v : σ) :
    coded push e h k (bits ++ rest) v = some ⟨out,rest,ss.foldl push v⟩ := by
  obtain ⟨_,_,_,_,header,body,rfl⟩ := yes
  rw [coded,List.append_assoc,Grammar.run_append _ header]
  exact read push body _ _

end RCompress.Brotli.Observe
