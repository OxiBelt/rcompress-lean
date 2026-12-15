import RCompress.Formats.Container.PaddingSize

namespace RCompress.Container.Pad.Budget
open Wire

def digits (t cap : Nat) := max (widthFor t) (t-cap)
def Fits (t cap k : Nat) := Feasible t k ∧ t-k ≤ cap
instance (t cap k : Nat) : Decidable (Fits t cap k) := by unfold Fits Feasible;infer_instance

variable {t cap k : Nat}

theorem choices (lo : 0 < t) (hi : t ≤ 2^63+8) :
    Fits t cap k ↔ digits t cap ≤ k ∧ k ≤ min 9 t := by
  constructor
  · rintro ⟨fit,le⟩
    have lower := smaller fit
    unfold Feasible at fit
    unfold digits
    omega
  · rintro ⟨low,upper⟩
    have least := optimal lo hi
    unfold digits at low
    have le : widthFor t ≤ k := by omega
    have pow := Nat.pow_le_pow_right (n := 128) (by decide) le
    unfold Feasible at least
    unfold Fits Feasible
    omega

theorem possible : (∃ k, Fits t cap k) ↔ 0 < t ∧ t ≤ 2^63+8 ∧ t ≤ cap+9 := by
  constructor
  · rintro ⟨k,⟨p,a,b,c⟩,d⟩
    have := Nat.pow_le_pow_right (n := 128) (by decide) a
    omega
  · rintro ⟨lo,hi,under⟩
    have least := optimal lo hi
    exact ⟨digits t cap,(choices lo hi).mpr ⟨Nat.le_refl _,by
      unfold Feasible at least
      unfold digits
      omega⟩⟩

def chunk (t k : Nat) : Chunk := ⟨field k (t-k),t-k,.padding (t-k)⟩
def put (t k : Nat) := field k (t-k) ++ List.replicate (t-k) 0

theorem emit (good : Fits t cap k) :
    Chunk.parser.accepts (chunk t k) (put t k) ∧
      (put t k).length = t ∧ (chunk t k).payloadSize ≤ cap := by
  obtain ⟨⟨pos,limit,le,high⟩,fits⟩ := good
  refine ⟨Chunk.parser_iff.mpr ?_,?_,fits⟩
  · exact ⟨⟨spells pos high,by rw [chunk,length];exact limit⟩,_,.padding _,List.length_replicate,rfl⟩
  · rw [put,List.length_append,length,List.length_replicate];omega

theorem image {c : Chunk} {bs : Bytes} (ok : Chunk.Word c bs)
    (kind : c.value = .padding c.payloadSize) (size : bs.length = t)
    (le : c.payloadSize ≤ cap) :
    Fits t cap c.lengthField.length ∧ c = chunk t c.lengthField.length ∧
      bs = put t c.lengthField.length := by
  have header := ok.1
  obtain ⟨_,_,data,_,eq⟩ := ok
  rw [kind] at data
  cases data
  have total : t-c.lengthField.length = c.payloadSize := by
    rw [eq,List.length_append,List.length_replicate] at size
    omega
  have bound := Varint.bound header
  have small := header.1.bounds
  refine ⟨?_,?_,?_⟩
  · unfold Fits Feasible
    rw [total]
    rw [eq,List.length_append,List.length_replicate] at size
    omega
  · rw [chunk,total,← by_length header.1,← kind]
  · rw [put,total,← by_length header.1,eq]

end RCompress.Container.Pad.Budget

namespace RCompress.Container.Pad.Budget

def options (t cap : Nat) :=
  if t ≤ 2^63+8 then List.range' (digits t cap) (min 9 t+1-digits t cap) else []

def choose (t cap : Nat) :=
  if 0 < t ∧ t ≤ 2^63+8 ∧ t ≤ cap+9 then some (digits t cap) else none

variable {t cap k : Nat}

theorem listed : k ∈ options t cap ↔ Fits t cap k := by
  by_cases pos : 0 < t
  · by_cases large : t ≤ 2^63+8
    · rw [options,ite_eq_left large,List.mem_range',choices pos large]
      constructor
      · rintro ⟨i,lt,eq⟩;omega
      · intro h;exact ⟨k-digits t cap,by omega,by omega⟩
    · rw [options,ite_eq_right large]
      constructor
      · simp
      · intro hit;have := possible.mp ⟨k,hit⟩;omega
  · have nil : t = 0 := by omega
    have first : widthFor 0 = 1 := by decide +kernel
    rw [nil]
    simp [options,digits,first,Fits,Feasible]
    omega

theorem best : choose t cap = some k ↔ Fits t cap k ∧ ∀ j, Fits t cap j → k ≤ j := by
  rw [choose]
  split
  next h =>
    have high := h.2.1
    have pos := h.1
    obtain ⟨j,fit⟩ := possible.mpr h
    obtain ⟨a,b⟩ := (choices pos high).mp fit
    have live : Fits t cap (digits t cap) :=
      (choices pos high).mpr ⟨Nat.le_refl _,Nat.le_trans a b⟩
    constructor
    · rintro eq
      cases eq
      exact ⟨live,fun _ yes => ((choices pos high).mp yes).1⟩
    · rintro ⟨good,least⟩
      exact congrArg some (Nat.le_antisymm ((choices pos high).mp good).1 (least _ live))
  next h =>
    refine ⟨by simp,?_⟩
    intro yes;exact False.elim (h (possible.mp ⟨_,yes.1⟩))

theorem efficient {j : Nat} (ok : Fits t cap k) (other : Fits t cap j)
    (earlier : j ≤ k) (smaller : t-j ≤ t-k) : j = k := by
  unfold Fits Feasible at ok other
  omega

theorem outside (t cap : Nat) :
    choose t cap = none ↔ t = 0 ∨ 2^63+8 < t ∨ cap+9 < t := by
  rw [choose]
  split <;> simp <;> omega

end RCompress.Container.Pad.Budget
