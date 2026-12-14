import RCompress.Cost.Debit
import RCompress.Cost.IslandSpace
import RCompress.Cost.CompleteFloor

namespace RCompress.Deflate.Screen
open Wire PrefixCode LZ RCompress.Deflate.Dynamic

variable {b : Books} {ts : List Token} {header code : Bits}

/-- Compare bits at the same block opening. The two control
    fields are priced on both sides outside this statement. -/
theorem advantage (h : HeaderSpec .complete b header) (ok : BodySpec b.ll b.dd ts code) :
    (body fixedLL fixedD ts).length + 80 ≤ header.length+code.length+credit ts := by
  obtain ⟨ready,rfl⟩ := body_encoding.mp ok
  have fee := h.complete_minimum.2.1
  unfold credit
  by_cases little : header.length < 94
  · have profile : Profile b false := by
      intro i high hit
      have := Island.high h high hit
      omega
    have rm := tokens profile ready;omega
  · have pos := b.ll.progress ready.1
    have rm := tokens (wide := true) (by intro _ _ _;rfl) ready;omega

theorem fixedWins (h : HeaderSpec .complete b header) (ok : BodySpec b.ll b.dd ts code)
    (small : credit ts ≤ 80) : (body fixedLL fixedD ts).length ≤ header.length+code.length := by
  have := advantage h ok;omega

theorem small (h : HeaderSpec .complete b header) (ok : BodySpec b.ll b.dd ts code)
    (few : ts.length ≤ 8) : (body fixedLL fixedD ts).length ≤ header.length+code.length :=
  fixedWins h ok (short few)

theorem only {xs : Bytes} (h : HeaderSpec .complete b header)
    (ok : BodySpec b.ll b.dd (xs.map Token.lit) code) (few : xs.length ≤ 10) :
    (body fixedLL fixedD (xs.map Token.lit)).length ≤ header.length+code.length :=
  fixedWins h ok (Nat.le_trans (literals xs) (by omega))

def safe (pos bits credit : Nat) := credit ≤ 80+(pos+bits+7)%8

theorem bytes (h : HeaderSpec .complete b header) (ok : BodySpec b.ll b.dd ts code)
    (pos : Nat) (early : safe pos (3+(body fixedLL fixedD ts).length) (credit ts)) :
    (pos+3+(body fixedLL fixedD ts).length+7)/8 ≤
      (pos+3+header.length+code.length+7)/8 := by
  have := advantage h ok
  unfold safe at early;omega

end RCompress.Deflate.Screen
