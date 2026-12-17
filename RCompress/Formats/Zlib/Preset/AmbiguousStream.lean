import RCompress.Formats.Zlib.Preset.CutoffFamily

namespace RCompress.Zlib.Preset
open Wire LZ

/-- A policy matching every externally selected preset on a catalogue. -/
def Resolves (m : Header) (ds : List Bytes) (f : Nat → Bytes → Option Bytes) :=
  ∀ d ∈ ds, ∀ k body, f k (m.bytes++body) = Zlib.decode (some d) k (m.bytes++body)

theorem noGuess {m : Header} (valid : m.Valid) (on : m.preset) :
    ¬∃ f, Resolves m [[1,2,1],[2,0,2]] f := by
  rintro ⟨f,all⟩
  have both := oneFile (a := [1,2,1]) (b := [2,0,2]) valid on rfl rfl (by decide +kernel)
  have a := all _ List.mem_cons_self 3 (envelope [1,2,1] (probe 2) [1,2,1])
  have b := all _ (List.mem_cons_of_mem _ List.mem_cons_self) 3 (envelope [1,2,1] (probe 2) [1,2,1])
  have contradiction := both.2.1.symm.trans (a.symm.trans (b.trans both.2.2))
  cases contradiction

theorem zeros (n : Nat) :
    Adler.run Adler.start (List.replicate n 0) = ⟨1,n%Adler.modulus⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ',Adler.run_append,ih]
    change Adler.step ⟨1,n%Adler.modulus⟩ 0 = _
    have eq : (1 + (0:UInt8).toNat)%Adler.modulus = 1 := by decide
    simp only [Adler.step,eq,Nat.mod_add_mod]

def longer (t : Bytes) := List.replicate Adler.modulus 0 ++ t

theorem sameIdentifier (t : Bytes) : Adler.digest (longer t) = Adler.digest t := by
  rw [Adler.digest,longer,Adler.run_append,zeros,Nat.mod_self]
  rfl

theorem missing (t : Bytes) : slot (longer t) t.length = some 0 ∧ slot t t.length = none := by
  constructor
  · rw [slot,longer,List.reverse_append,List.getElem?_append_right (by simp)]
    rw [List.length_reverse,Nat.sub_self,List.reverse_replicate,
      List.getElem?_replicate_of_lt (by decide : 0 < Adler.modulus)]
  · exact absent (Nat.not_lt.mpr (Nat.le_refl _))

theorem shortAndLong (w : Nat) (t : Bytes) :
    retain w (longer t) = retain w t ↔ w ≤ t.length := by
  refine ⟨fun eq => Nat.le_of_not_gt fun gt => ?_,fun le => lastPositions le _⟩
  have yes := (visible ..).mp eq t.length gt
  rw [(missing t).1,(missing t).2] at yes
  contradiction

end RCompress.Zlib.Preset
