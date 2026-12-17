import RCompress.Formats.Zlib.Preset.ProbeThreshold

namespace RCompress.Zlib.Preset
open Wire LZ

open Deflate

def fields (ts : List Token) := (bill (directCharge fixedPrice 1) ts).bits

theorem cons (t : Token) (ts : List Token) : fields (t::ts) = fixedPrice t + fields ts := by
  rw [fields,bill,Cost.thenDo]
  cases t <;> rfl

theorem framed {ts : List Token} {bs : Bits} (body : BodySpec fixedLL fixedD ts bs) :
    bs.length+3 = fields ts + 10 := by
  obtain ⟨_,rfl⟩ := body_encoding.mp body
  rw [fixed_body_length ts 1,fields,Nat.add_assoc]

theorem cheapest (d n : Nat) : fixedPrice (.copy d 3) ≤ fixedPrice (.copy d n) := by
  simp only [fixedPrice]
  rw [show symbolWidth (lengthSymbol 3) + (Band.selected lengths 3).width = 7 by decide +kernel]
  have le : 7 ≤ symbolWidth (lengthSymbol n) := by
    unfold symbolWidth
    repeat' first | omega | split
  omega

variable {n d w b : Nat} {h a : Bytes}

theorem limited (step : Step (Fused.policy w) h (.copy d n) a)
    (size : fixedPrice (.copy d n) + 10 ≤ 8*b) : d ≤ reach w b := by
  have hit : 0 < d := step.2.2.1
  have win : d ≤ min 32768 w := step.1.1
  have le := cheapest d n
  have cap : d-1 < 32768 := by omega
  have len : (probe (d-1)).length ≤ b := by
    rw [cost,Nat.sub_add_cancel hit]
    omega
  have pos := (fits cap b).mp len
  rw [reach];omega

theorem migrate {t : Token} {g : Bytes} (agree : retain (reach w b) h = retain (reach w b) g)
    (step : Step (Fused.policy w) h t a) (size : fixedPrice t+10 ≤ 8*b) :
    Step (Fused.policy w) g t a := by
  cases t with
  | lit => exact step
  | copy d n =>
    have hi := limited step size
    have src := (copy_retain hi).mpr step.2.2
    rw [agree] at src
    exact ⟨step.1,step.2.1,(copy_retain hi).mp src⟩

end RCompress.Zlib.Preset
