import RCompress.Spec.BoundedAdvance

namespace RCompress.Brotli.Micro
open Wire Rolling

variable {k q : Nat} {u : Node} {t : Tail} {b : Bank}

theorem innerReady (size : Sound (.inner t b)) (bs : Bits) (k q : Nat) :
    Certified (step k q (.inner t b) bs) := by
  obtain ⟨table,cats⟩ := size
  rw [step];split
  next done =>
    rw [afterInsert];split
    · exact ⟨table,cats⟩
    next nz =>
      cases hit : (t.dist b).run bs with
      | none =>
        exact ⟨⟨table,cats⟩,by simp only [Stuck,done,↓reduceIte];exact ⟨nz,hit⟩⟩
      | some pair =>
        obtain ⟨⟨v,a⟩,r⟩ := pair
        have valid := (Limit.refBits table cats.distances hit).2
        dsimp only
        split
        · trivial
        next op _ =>
          dsimp only [pay];split
          · exact ⟨table,cats.literals,cats.commands,valid⟩
          · apply kickReady;exact ⟨table,cats.literals,cats.commands,valid⟩
  next live =>
    rw [readOne]
    cases hit : (t.letter b).run bs with
    | none => exact ⟨⟨table,cats⟩,by simp only [Stuck,live,↓reduceIte];exact hit⟩
    | some pair =>
      obtain ⟨⟨x,a⟩,r⟩ := pair
      have valid := (Limit.literalBits table cats.literals hit).2
      apply kickReady;exact ⟨table,valid,cats.commands,cats.distances⟩

theorem drivesReady {u : Node} (live : Ready k u) (size : Sound u) (bs : Bits) :
    Certified (drive k q u bs live) := by
  have valid : Certified (step k q u bs) := by
    obtain ⟨_,_,rel⟩ := live
    cases rel with
    | outer ok => exact engageReady ok size _ _ _
    | inner => exact innerReady size _ _ _
  rw [drive];split
  next z r hit =>
    rw [hit] at valid
    exact drivesReady (live.continueTo hit).1 valid r
  all_goals
    rename_i hit
    rw [hit] at valid;exact valid
termination_by score k u bs
decreasing_by apply (live.continueTo (q := q) _).2;assumption

end RCompress.Brotli.Micro
