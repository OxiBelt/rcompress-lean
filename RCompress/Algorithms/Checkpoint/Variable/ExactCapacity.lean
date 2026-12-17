import RCompress.Algorithms.Checkpoint.Variable.RankWitness
import RCompress.Algorithms.Checkpoint.Variable.SuccessCapacity

namespace RCompress.LZ.Checkpoint.Variable
open Credit

variable {p : Limits} {k r i : Nat} {ts : List Token}

theorem roundTrip (p : Limits) (r k : Nat) (ts : List Token) (h : Bytes) :
    stream p r (exampleSource p r k ts (rank p r k ts h)) k ts =
      stream p r h k ts :=
  (rankEq ..).mpr (realizes (fits ..))

def Represents (p : Limits) (r k : Nat) (ts : List Token) (slots : Nat) :=
  ∃ (save : Bytes → Nat) (openState : Nat → Except Fault (Bytes × State)),
    ∀ h : Bytes, save h < slots ∧ openState (save h) = stream p r h k ts

theorem minimum (p : Limits) (r k : Nat) (ts : List Token) (slots : Nat) :
    Represents p r k ts slots ↔ total p r k ts ≤ slots := by
  constructor
  · rintro ⟨f,g,valid⟩
    refine injectStates _ (widthPositive ..) slots (exampleSource p r k ts) f
      (fun _ _ => (valid _).1) ?_
    intro i j a b same
    have eq : stream p r (exampleSource p r k ts i) k ts =
        stream p r (exampleSource p r k ts j) k ts := by
      rw [← (valid _).2,← (valid _).2,same]
    have codeEq := (rankEq ..).mp eq
    rwa [realizes a,realizes b] at codeEq
  · intro enough
    exact ⟨rank p r k ts,fun v => stream p r (exampleSource p r k ts v) k ts,
      fun h => ⟨Nat.lt_of_lt_of_le (fits ..) enough,roundTrip ..⟩⟩

end RCompress.LZ.Checkpoint.Variable
