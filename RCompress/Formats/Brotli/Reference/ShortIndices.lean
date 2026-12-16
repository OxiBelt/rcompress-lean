import RCompress.Formats.Brotli.Reference.WideEnvelope

namespace RCompress.Brotli.Singleton
open Wire Encode

def recent (d : Nat) : Index :=
  ⟨([8,6,4,0,5,7,9,14,12,10,1,11,13,15,2,3] : List Nat)[d-1]?.getD 0,0⟩

def start : ConfigId := (0,0)
def medium : ConfigId := (2,12)
def long : ConfigId := (3,14)
def last : ConfigId := (3,15)
def wide : ConfigId := (2,0)

theorem cache :
    ∀ i : Fin 16,
      legal false start (recent (i.val+1)) (i.val+1) ∧
      fee false start (recent (i.val+1)) = 6 := by
  unfold legal Index.Valid
  decide +kernel

theorem initial {d : Nat} (lo : 0 < d) (hi : d ≤ 16) :
    legal false start (recent d) d ∧ fee false start (recent d) = 6 := by
  have h := cache ⟨d-1,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using h

theorem noSeventh {c : ConfigId} {i : Index} {d : Nat} (ok : legal false c i d)
    (size : fee false c i ≤ 7) : d ≤ 16 := by
  obtain ⟨_,h,_⟩ := regularLow ok
  rw [regular] at h
  split at h
  · omega
  · rw [ite_eq_left (by omega)] at h;exact h

theorem direct {d : Nat} (lo : 0 < d) (hi : d ≤ 48) :
    legal false medium (numeric (params false medium) d) d ∧
      fee false medium (numeric (params false medium) d) ≤ 8 := by
  exact eligible (k := 0) lo hi (by decide +kernel)

end RCompress.Brotli.Singleton
