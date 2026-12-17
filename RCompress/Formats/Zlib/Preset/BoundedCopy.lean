import RCompress.Formats.Zlib.Preset.ProbeLower

import RCompress.Cost.HeaderFloor

namespace RCompress.Zlib.Preset
open Wire LZ

open Deflate

variable {w b pos : Nat} {h g out : Bytes} {ts : List Token}
    {last : Bool} {rule : Dynamic.Rule} {bits : Bits}

theorem extend {k : Nat} (eq : retain k h = retain k g) (a : Bytes) :
    retain k (h++a) = retain k (g++a) := by
  rw [←retain_append k h,eq,retain_append]

theorem fixed (ok : Expands (Fused.policy w) h ts out)
    (size : fields ts+10 ≤ 8*b)
    (eq : retain (reach w b) h = retain (reach w b) g) :
    Expands (Fused.policy w) g ts out := by
  induction ok generalizing g with
  | nil => exact .nil _
  | cons head _ ih =>
    rw [cons] at size
    exact .cons (migrate eq head (by omega)) (ih (by omega) (extend eq _))

theorem full (sufficient : 5 ≤ b) :
    reach w b = (Fused.policy w).window := by
  simp [reach,radius,Fused.policy,Nat.min_comm,show ¬b < 3 by omega,
    show b ≠ 3 by omega,show b ≠ 4 by omega]

theorem block (ok : Block rule w pos h last out bits) (size : bits.length ≤ 8*b)
    (eq : retain (reach w b) h = retain (reach w b) g) :
    Block rule w pos g last out bits := by
  by_cases wide : 5 ≤ b
  · rw [full wide] at eq
    have tr : truncate w h = truncate w g := eq
    exact block_trim.mp (tr ▸ block_trim.mpr ok)
  cases ok with
  | stored code => exact .stored code
  | fixed spec =>
    obtain ⟨_,wire,data⟩ := spec
    have bits := framed wire
    simp only [List.length_cons] at size
    exact .fixed ⟨_,wire,fixed data (by omega) eq⟩
  | dynamic header _ =>
    have len := header.minimum.1
    simp only [List.length_cons,List.length_append] at size
    omega

end RCompress.Zlib.Preset
