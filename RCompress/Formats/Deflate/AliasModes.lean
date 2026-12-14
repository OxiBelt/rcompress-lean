import RCompress.Formats.Deflate.AliasDelegate

namespace RCompress.Deflate.Variant.Learn
open LZ Wire RCompress.Deflate.Dynamic

def encodeOne (b : Books) (mode : Bool) : Token → Bits
  | .copy d n => if mode ∧ n = 258 then alternate b d else emit b.ll b.dd (some (.copy d n))
  | .lit a => emit b.ll b.dd (some (.lit a))

def wire (b : Books) (mode : Bool) : List Token → Bits
  | [] => emit b.ll b.dd none
  | t::ts => encodeOne b mode t ++ wire b mode ts

theorem proxy (b : Books) (d : Nat) :
    (permitted b.ll b.dd (some (.copy d 257)) ↔ canUse b.ll b.dd d) ∧
    (emit b.ll b.dd (some (.copy d 257))).length = (alternate b d).length := by
  have index : lengthSymbol 257 = 284 ∧ Band.tailBits lengths 257 = low 5 30 := by decide +kernel
  simp [permitted,index.1,index.2,canUse,emit,alternate,other]

theorem agreement (b : Books) (t : Token) :
    encodeOne b (prefer b) t = pick b (some t) := by
  cases t with
  | lit => rfl
  | copy d n =>
    by_cases eq : n = 258
    · subst n;simp [encodeOne,pick,standard]
    · rw [encodeOne,ite_eq_right (by simp [eq])]
      unfold pick;split <;> grind

theorem canonical (b : Books) (ts : List Token) : wire b (prefer b) ts = shortest b ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => rw [wire,shortest,agreement,ih]

variable {b : Books} {t : Token} {ts : List Token} {bs : Bits} {mode : Bool}

theorem realized (ok : permitted b.ll b.dd (some (mapToken mode t))) :
    Event b.ll b.dd (some t) (encodeOne b mode t) := by
  cases t with
  | lit => exact encoding.mpr (Or.inl ⟨ok,rfl⟩)
  | copy d n =>
    rw [mapToken] at ok
    rw [encodeOne]
    split
    next h =>
      rw [ite_eq_left h] at ok
      rw [h.2]
      exact encoding.mpr (Or.inr ⟨_,rfl,(proxy ..).1.mp ok,rfl⟩)
    next h =>
      rw [ite_eq_right h] at ok
      exact encoding.mpr (Or.inl ⟨ok,rfl⟩)

theorem width (b : Books) (mode : Bool) (t : Token) :
    (encodeOne b mode t).length =
      (emit b.ll b.dd (some (mapToken mode t))).length := by
  cases t with
  | lit => rfl
  | copy d n =>
    rw [encodeOne,mapToken]
    split
    · exact (proxy ..).2.symm
    · rfl

theorem represent (ok : Event b.ll b.dd (some t) bs) :
    permitted b.ll b.dd (some (mapToken (prefer b) t)) := by
  have valid := (best ok).1
  by_cases full : ∃ d, t = .copy d 258
  · obtain ⟨d,rfl⟩ := full
    obtain ⟨joint,one⟩ := choices.mp ok
    rw [mapToken]
    split
    next p =>
      rw [(proxy ..).1,extra_iff]
      exact ⟨joint,(of_decide_eq_true p.1).1⟩
    next p =>
      rw [strict_iff]
      refine ⟨joint,?_⟩
      simp only [prefer,decide_eq_true_eq,and_true] at p
      grind
  · have orig : permitted b.ll b.dd (some t) := by
      rcases encoding.mp valid with ⟨h,_⟩|⟨_,eq,_⟩
      · exact h
      · exact False.elim (full ⟨_,Option.some.inj eq⟩)
    cases t with
    | lit => exact orig
    | copy d n =>
      rw [mapToken,ite_eq_right (fun h => full ⟨d,by rw [h.2]⟩)]
      exact orig

theorem sound (ok : Ready b.ll b.dd (sample mode ts)) : Events b.ll b.dd ts (wire b mode ts) := by
  induction ts with
  | nil => exact .endCode (encoding.mpr (Or.inl ⟨ok.1,rfl⟩))
  | cons t ts ih =>
    obtain ⟨first,more⟩ := ready_cons.mp ok
    exact .next (realized first) (ih more)

theorem measure (b : Books) (mode : Bool) (ts : List Token) :
    (wire b mode ts).length = (body b.ll b.dd (sample mode ts)).length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [wire,show sample mode (t::ts) = mapToken mode t::sample mode ts from rfl,
      body,List.length_append,List.length_append,width,ih]

theorem cover (ok : Events b.ll b.dd ts bs) :
    Ready b.ll b.dd (sample (prefer b) ts) ∧
      (body b.ll b.dd (sample (prefer b) ts)).length ≤ bs.length := by
  refine ⟨?_,by rw [← measure,canonical];exact (optimal ok).2⟩
  induction ok with
  | endCode endCode =>
    rcases encoding.mp endCode with ⟨h,_⟩|⟨_,eq,_⟩
    · exact ⟨h,by simp [sample]⟩
    · contradiction
  | next first _ ih => exact ready_cons.mpr ⟨represent first,ih⟩

end RCompress.Deflate.Variant.Learn
