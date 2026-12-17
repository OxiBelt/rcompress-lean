import RCompress.Formats.Container.Profiles.PossibleProfiles
import RCompress.Core.Numbering

namespace RCompress.Container.Profiles
open RCompress.Container.Stream

def profiles : List Profile :=
  [⟨.main,false⟩,⟨.main,true⟩,⟨.ordering,false⟩,⟨.ordering,true⟩]

def indicator (xs : Bytes) (p : Profile) := (Container.inspect p xs).isSome

def sample (i : Fin 5) : Bytes :=
  let data := [3,2,0,0]
  let ender := [3,10,0,0,0]
  Frame.signature ++ match i.val with
  | 0 => [0]
  | 1 => 0::data
  | 2 => 4::data++ender
  | 3 => 4::data
  | _ => 0::data++ender

theorem different : ∀ i j : Fin 5,
    profiles.map (indicator (sample i)) = profiles.map (indicator (sample j)) → i = j := by
  decide +kernel

def rank : Verdict → Nat
  | .neither => 0
  | .accepts .main pad => 1+pad.toNat
  | .accepts .ordering pad => 3+pad.toNat

def unrank : Nat → Verdict
  | 1 => .accepts .main false
  | 2 => .accepts .main true
  | 3 => .accepts .ordering false
  | 4 => .accepts .ordering true
  | _ => .neither

theorem code (q : Verdict) : rank q < 5 ∧ unrank (rank q) = q := by
  rcases q with _|⟨_|_,_|_⟩ <;> decide

def classify (xs : Bytes) := ((Frame.parse xs).map (fun f => verdict (scores f))).getD .neither

theorem classifyEq (xs : Bytes) (p : Profile) :
    (classify xs).allows p = indicator xs p := by
  rw [classify,indicator,Container.inspect]
  cases read : Frame.parse xs with
  | none => rfl
  | some f =>
    have ok := Frame.parse_iff.mp read
    simp only [Option.map_some,Option.getD_some,Option.bind_eq_bind,Option.bind_some,collapse _ (exclusiveScores ok)]
    have same := Bool.eq_iff_iff.mpr ((layoutAnswer ok p).trans layout_iff.symm)
    rw [same]
    split <;> simp_all

def ExactCode (n : Nat) :=
  ∃ (save : Bytes → Nat) (read : Nat → Profile → Bool), ∀ xs,
    save xs < n ∧ ∀ p, read (save xs) p = indicator xs p

theorem minimal (n : Nat) : ExactCode n ↔ 5 ≤ n := by
  constructor
  · rintro ⟨save,read,result⟩
    apply (Numbering.numbers 5 (by decide)).minimum (fun i => save (sample i)) _ n
      (fun i => (result _).1)
    intro i j eq
    apply different
    apply List.map_congr_left
    intro p _
    rw [← (result _).2,← (result _).2,eq]
  · intro le
    refine ⟨fun xs => rank (classify xs),fun i p => (unrank i).allows p,?_⟩
    intro xs
    refine ⟨Nat.lt_of_lt_of_le (code _).1 le,?_⟩
    intro p
    dsimp only
    rw [(code _).2,classifyEq]

end RCompress.Container.Profiles
