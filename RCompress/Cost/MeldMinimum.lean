import RCompress.Formats.Deflate.MeldFrame

namespace RCompress.Deflate.Collect
open Wire Splice

theorem pushForward {p q : Nat} (n : Nat) (gap : p+8*n ≤ q) (ps : List Piece) :
    Align.endAt p ps + 8*n ≤ Align.endAt q ps := by
  induction ps generalizing p q with
  | nil => exact gap
  | cons a ps ih =>
    rw [Align.cons,Align.cons]
    apply ih
    cases a <;> simp only [Piece.span,padding] <;> omega

theorem floor {ps : List Piece} {ts : List LZ.Token} (ok : Parts .complete ps ts) (p : Nat) :
    p+10*ps.length ≤ Align.endAt p ps := by
  induction ok generalizing p with
  | nil => simp
  | @cons a ps _ _ first _ ih =>
    rw [Align.cons,List.length_cons]
    have step := Patch.span first p
    have tail := ih (p+a.span p)
    omega

theorem interest {cs : List Align.Chunk} {mode : Align.Permit} {ps : List Piece}
    {p : Nat} {bill : Align.Bill} (plan : Align.Plan .complete mode p cs ps bill) :
    Align.endAt p (cs.flatMap Align.Chunk.data) + 8*bill.inserted ≤ bill.finish := by
  induction plan with
  | @finish p pad ok _ =>
    have := floor ok p
    simp only [List.flatMap_nil,Align.empty];omega
  | @step p pad c cs ps v ok _ _ ih =>
    have le := floor ok p
    have step := pushForward pad.length (by omega : p+8*pad.length ≤ Align.endAt p pad)
      (c.data++cs.flatMap Align.Chunk.data)
    rw [Align.append,Align.append] at step
    rw [List.flatMap_cons,Align.append]
    simp only [Align.Bill.pay];omega

def raw (fs : List Entry) := output (rawParts fs)

theorem noFiller (r : Dynamic.Rule) (p : Nat) (cs : List Align.Chunk) :
    ∃ v, Align.Plan r Align.free p cs (cs.flatMap Align.Chunk.data) v ∧ v.inserted = 0 := by
  induction cs generalizing p with
  | nil => exact ⟨_,.finish .nil trivial,rfl⟩
  | cons c cs ih =>
    obtain ⟨v,path,eq⟩ := ih (Align.endAt p c.data)
    exact ⟨_,.step .nil trivial path,by simp [Align.Bill.pay,eq]⟩

variable {fs : List Entry} {ps : List Piece} {bill : Align.Bill} {mode : Align.Permit}

theorem minimal (plan : Align.Plan .complete mode 0 (chunks fs) ps bill) :
    (raw fs).length + bill.inserted ≤ (output ps).length := by
  have le := interest plan
  rw [← plan.ending] at le
  simp only [chunks,List.flatMap_map,Align.endAt] at le
  change 0+(encode 0 (rawParts fs)).length+8*bill.inserted ≤ 0+(encode 0 ps).length at le
  simp only [raw,written,pack_length];omega

end RCompress.Deflate.Collect
