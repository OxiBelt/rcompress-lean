import RCompress.Cost.PriceBucket
import RCompress.Formats.Brotli.Metadata
import RCompress.Formats.Shared.Split

namespace RCompress.Brotli.Bridge.Spectrum
open Wire PhaseMap Resize Uniform

/-- A single row is reusable at every legal source assignment,
    with no references whose addresses would need to be checked. -/
def Piece (last : Bool) (row : Row) :=
  ∀ (e : Environment) (h : History), ∃ out, Block e h last out row []

def Universal (rows : List Row) :=
  ∀ (e : Environment) (h : History), ∃ out, Program e h out rows []

def Real (n : Nat) := ∃ rows, Universal rows ∧ suffixPrice false rows = n

theorem prepend {r rs} (piece : Piece false r) (tail : Universal rs) :
    Universal (r::rs) := by
  intro e h
  obtain ⟨_,first⟩ := piece e h
  obtain ⟨_,last⟩ := tail e _
  exact ⟨_,.more first last⟩

theorem endRow {r} (piece : Piece true r) : Universal [r] := by
  intro e h
  obtain ⟨_,step⟩ := piece e h
  exact ⟨_,.last step⟩

def ending : Row := ⟨stop,.empty⟩
def skip (b : Bool) : Row := ⟨Meta.opening b 0,.aligned []⟩
def single : Row := ⟨smallRaw 1,.aligned [0]⟩

theorem done : Real 2 :=
  ⟨[ending],endRow (fun _ h => ⟨h,.part stop_ok .empty⟩),by
    simp only [suffixPrice,ending,Row.effect,before_linear]; rfl⟩

theorem blank (b : Bool) : Piece b (skip b) := fun _ h =>
  ⟨h,.part (Meta.header_ok b (by decide : 0 ≤ 16777216)) (.skip rfl)⟩

theorem skip_price (n : Nat) (b : Bool) :
    ((skip b).effect false).prepend n = (if b then 7 else 6) + up n := by
  simp only [skip,Row.effect,before_align,List.length_nil,Nat.mul_zero,Nat.zero_add]
  cases b <;> rfl

theorem last_skip : Real 7 := by
  refine ⟨_,endRow (blank true),?_⟩
  rw [suffixPrice,suffixPrice,skip_price]
  rfl

theorem many_skips (n : Nat) : Real (14+8*n) := by
  induction n with
  | zero =>
    obtain ⟨_,ok,len⟩ := done
    refine ⟨_,prepend (blank false) ok,?_⟩
    rw [suffixPrice,skip_price,len]
    rfl
  | succ n ih =>
    obtain ⟨_,ok,len⟩ := ih
    refine ⟨_,prepend (blank false) ok,?_⟩
    rw [suffixPrice,skip_price,len]
    change 6 + up _ = _
    unfold up;omega

theorem raw_prefix {n : Nat} (tail : Real n) : Real (28+up n) := by
  have openRaw : Piece false single := fun _ h =>
    ⟨_,.part (smallRaw_read (by decide : 0 < 1) (by decide)) (.raw rfl)⟩
  obtain ⟨_,ok,len⟩ := tail
  refine ⟨_,prepend openRaw ok,?_⟩
  rw [suffixPrice,len]
  simp only [single,Row.effect,before_align,raw_length,List.length_cons,List.length_nil,up]
  omega

theorem leading_raw (n : Nat) : Real (36+8*n) := by
  cases n with
  | zero => exact raw_prefix done
  | succ n =>
    rw [show 36+8*(n+1) = 28+up (14+8*n) by unfold up;omega]
    exact raw_prefix (many_skips n)

end RCompress.Brotli.Bridge.Spectrum
