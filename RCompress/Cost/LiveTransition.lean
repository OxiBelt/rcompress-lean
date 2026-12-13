import RCompress.Formats.Zstd.FSE.LiveExact
import RCompress.Cost.BoundedSize

namespace RCompress.Zstd.FSE.Compact
open Wire

/-- Instrument the compact parser at each frequency boundary. -/
structure Point where
  mass : Nat
  start : Nat
  rev : Entries
  slots : Nat
  bits : Bits

inductive Action
  | halt (result : Option (Entries × Bits))
  | advance (next : Point)

def Point.step (s : Point) : Action :=
  if s.mass = 0 then .halt (some (s.rev.reverse,s.bits))
  else if s.slots = 0 then .halt none
  else
    match getBound (s.mass+1) s.bits with
    | none => .halt none
    | some (x,r) =>
      if x = 1 then
        match skip 0 s.slots r with
        | none => .halt none
        | some (z,t) =>
          if z < s.slots then
            .advance ⟨s.mass,s.start+(z+1),s.rev,s.slots-(z+1),t⟩
          else .halt none
      else
        .advance ⟨s.mass-(frequency x).natAbs,s.start+1,
          (s.start,frequency x)::s.rev,s.slots-1,r⟩

def Point.decode (s : Point) := scan s.mass s.start s.rev s.slots s.bits
def Point.credit (s : Point) := s.mass+s.rev.length

structure Moves (s t : Point) : Prop where
  decode : s.decode = t.decode
  budget : t.credit ≤ s.credit
  reach : t.start+t.slots = s.start+s.slots
  progress : t.slots < s.slots
  consumed : t.bits.length < s.bits.length

def Agrees (s : Point) : Action → Prop
  | .halt result => s.decode = result
  | .advance next => Moves s next

theorem agrees (s : Point) : Agrees s s.step := by
  rw [Point.step,Agrees.eq_def]
  unfold Point.decode
  rw [scan]
  by_cases complete : s.mass = 0
  · simp [complete]
  by_cases depleted : s.slots = 0
  · simp [complete,depleted]
  simp only [complete,depleted,↓reduceIte,Option.bind_eq_bind]
  cases field : getBound (s.mass+1) s.bits with
  | none => rfl
  | some parsed =>
    obtain ⟨x,r⟩ := parsed
    obtain ⟨head,word,eq⟩ := (getBound_exact (Nat.zero_lt_succ _) ..).mp field
    have need := (fieldUse (Nat.pos_of_ne_zero complete) word).one
    have len := congrArg List.length eq
    rw [List.length_append] at len
    dsimp only [Option.bind_some]
    by_cases zero : x = 1
    · subst x;simp only [↓reduceIte]
      cases seen : skip 0 s.slots r with
      | none => rfl
      | some pair =>
        obtain ⟨z,t⟩ := pair
        have used := seen
        rw [skip_zero] at used
        obtain ⟨_,_,same⟩ := zeros_sound used
        have rest := congrArg List.length same
        rw [List.length_append] at rest
        dsimp only [Option.bind_some]
        by_cases zfits : z < s.slots
        · simp only [zfits,↓reduceIte]
          refine ⟨?_,Nat.le_refl _,?_,?_,?_⟩
          · change s.decode = _
            rw [Point.decode,scan,ite_eq_right complete,ite_eq_right depleted,field]
            simp only [Option.bind_eq_bind,Option.bind_some,↓reduceIte,seen,zfits];rfl
          all_goals dsimp only;omega
        · simp only [zfits,↓reduceIte]
    · have pos := (frequency_bound _ _ (Nat.pos_of_ne_zero complete) word.1 zero).1
      rw [ite_eq_right zero,ite_eq_right zero]
      refine ⟨?_,?_,?_,?_,?_⟩
      · rw [Point.decode,scan,ite_eq_right complete,ite_eq_right depleted,field]
        simp only [Option.bind_eq_bind,Option.bind_some,zero,↓reduceIte];rfl
      all_goals dsimp only [Point.credit,List.length_cons];omega

end RCompress.Zstd.FSE.Compact
