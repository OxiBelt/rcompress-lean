import RCompress.Formats.Brotli.Scalars.ProgressionBridge

namespace RCompress.Brotli.Scalars

namespace Mask

abbrev Code := Fin 67714

def pack : Mask → Code
  | reject => 0
  | any => 1
  | low7 a => ⟨2+a.val,by omega⟩
  | low11 a => ⟨130+a.val,by omega⟩
  | only a => ⟨2178+a.val,by omega⟩

def unpack (i : Code) : Mask :=
  if i.val < 1 then reject
  else if i.val < 2 then any
  else if h : i.val < 130 then low7 ⟨i.val-2,by omega⟩
  else if h : i.val < 2178 then low11 ⟨i.val-130,by omega⟩
  else only ⟨i.val-2178,by omega⟩

theorem encodeDecode (a : Mask) : unpack a.pack = a := by
  cases a with
  | reject | any => rfl
  | low7 k =>
    have hi : 2+k.val < 130 := by omega
    simp [unpack,pack,hi]
  | low11 k =>
    have hi : 130+k.val < 2178 := by omega
    simp [unpack,pack,hi,show ¬130+k.val < 2 by omega,show ¬130+k.val < 130 by omega]
  | only k => simp [unpack,pack,show ¬2178+k.val < 2 by omega,show ¬2178+k.val < 130 by omega,
      show ¬2178+k.val < 2178 by omega]

theorem decodeEncode (i : Code) : (unpack i).pack = i := by
  rw [unpack]
  repeat' split
  all_goals apply Fin.ext; simp [pack] <;> omega

def stepCode (c : Code) (a : Mask) : Code := ((unpack c).meet a).pack

theorem foldCode (xs : List Mask) (s : Mask) :
    unpack (xs.foldl stepCode s.pack) = xs.foldl meet s := by
  induction xs generalizing s with
  | nil => exact encodeDecode s
  | cons a xs ih =>
    rw [List.foldl_cons,List.foldl_cons,stepCode,encodeDecode,ih]

theorem seventeen : 2^16 < 67714 ∧ 67714 ≤ 2^17 := by decide

end Mask

end RCompress.Brotli.Scalars
