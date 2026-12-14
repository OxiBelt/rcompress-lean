import RCompress.Formats.Deflate.AliasLearned

namespace RCompress.Deflate.Variant.Enumeration
open LZ Wire RCompress.Deflate.Dynamic

def options : Token → List Token
  | .lit a => [.lit a]
  | .copy d n => if n = 258 then [.copy d n,.copy d 257] else [.copy d n]

def schedules : List Token → List (List Token)
  | [] => [[]]
  | t::ts =>
    let tail := schedules ts
    (options t).flatMap fun u => tail.map (u::·)

variable {ts us : List Token} {t u : Token}

theorem option_iff : u ∈ options t ↔ ∃ f, u = Learn.mapToken f t := by
  cases t with
  | lit => simp [options,Learn.mapToken]
  | copy d n =>
    by_cases eq : n = 258
    · simp [options,eq,Learn.mapToken,Bool.exists_bool]
    · simp [options,eq,Learn.mapToken]

theorem step :
    u::us ∈ schedules (t::ts) ↔ u ∈ options t ∧ us ∈ schedules ts := by
  simp [schedules]

theorem uniform (f : Bool) (ts : List Token) : Learn.sample f ts ∈ schedules ts := by
  induction ts with
  | nil => exact List.mem_cons_self
  | cons t ts ih => exact step.mpr ⟨option_iff.mpr ⟨f,rfl⟩,ih⟩

theorem volume (ts : List Token) : (schedules ts).length = 2 ^ count258 ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases t with
    | lit => simp [schedules,options,count258,ih]
    | copy d n =>
      by_cases eq : n = 258 <;>
        simp [schedules,options,count258,ih,eq,Nat.pow_succ,Nat.mul_two]

theorem range (valid : Ready fixedLL fixedD ts) (mem : us ∈ schedules ts) :
    Ready fixedLL fixedD us := by
  induction ts generalizing us with
  | nil =>
    simp [schedules] at mem
    subst us
    exact valid
  | cons t ts ih =>
    obtain ⟨u,option,pick⟩ := List.mem_flatMap.mp mem
    obtain ⟨tail,taken,rfl⟩ := List.mem_map.mp pick
    obtain ⟨flag,rfl⟩ := option_iff.mp option
    exact ready_cons.mpr ⟨(ready_cons.mp (Learn.fit valid flag)).1,
      ih (ready_cons.mp valid).2 taken⟩

end RCompress.Deflate.Variant.Enumeration
