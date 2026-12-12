import RCompress.Formats.Container.Two
import RCompress.Formats.Container.Credit

namespace RCompress.Container.Two
open Brotli.Resume

variable {p : Policy} {s : Brotli.Standard} {n m k i : Nat} {a b xs out : Bytes}

theorem first_available {t : Machine} {j : Nat}
    (transition : Transition p s {} k (fst a n).offset (fst a n).chunk.value t j) :
    ((start s.context (Brotli.ordinary s) false).feed k a).available n = true := by
  change Transition p s {} k 5 (.content (first n) _ a) t j at transition
  cases transition with
  | item decoded _ =>
    cases decoded with
    | compressed link cut =>
      cases link with
      | brotli =>
        obtain ⟨visible,offered,_⟩ := cut.2.2.2
        rw [cut.consumed] at offered
        apply Cursor.available_iff.mpr
        exact ⟨visible,by simpa only [Channel.init,Nat.add_zero,Nat.zero_add] using offered⟩

theorem required {archive : Archive} (l : n < 2^63) (r : m < 2^63)
    (size : a.length+b.length+12 < 2^63)
    (success : extract p s k (emit p.profile a b n m) = some archive) :
    ((start s.context (Brotli.ordinary s) false).feed (n+m) a).available n = true := by
  obtain ⟨f,result,_,layout,run,finalState,_⟩ := extract_iff.mp success
  have same := Option.some.inj
    ((inspect_iff.mpr layout).symm.trans (inspect_iff.mpr (ready p.profile l r size)))
  subst f
  have steps := (run.reprice finalState 0).2
  change Run p s {} (n + (m+0) + 0) [fst a n,snd a b n m] result 0 at steps
  rw [Nat.add_zero,Nat.add_zero] at steps
  cases steps with
  | cons step _ => exact first_available step

def divide (prof : Profile) (wire : Bytes) (i left total : Nat) :=
  emit prof (wire.take i) (wire.drop i) left (total-left)

def firstCut (s : Brotli.Standard) (wire : Bytes) (target total : Nat) :=
  findCut s.context (Brotli.ordinary s) false total target wire

def encode (s : Brotli.Standard) (prof : Profile) (wire : Bytes) (target total : Nat) :=
  divide prof wire (firstCut s wire target total).index target total

theorem exact_threshold (p : Policy) (stream : Brotli.Stream s.context (Brotli.ordinary s) false xs out)
    (fit : n ≤ out.length) (len : out.length < 2^63) (tiny : xs.length+12 < 2^63)
    (index : i ≤ xs.length) (budget : out.length ≤ k) :
    unpack p s k (divide p.profile xs i n out.length) = some [out] ↔
      (firstCut s xs n out.length).index ≤ i := by
  have size : (xs.take i).length+(xs.drop i).length+12 < 2^63 := by
    rw [List.length_take,List.length_drop];omega
  constructor
  · intro ok
    obtain ⟨archive,valid,_⟩ := unpack_iff.mp ok
    have hit := required (s := s) (p := p) (n := n) (m := out.length-n) (by omega)
      (by omega) size (extract_iff.mpr valid)
    rw [Nat.add_sub_of_le fit] at hit
    exact (cut_iff index).mp hit
  · intro lower
    have timely := (cut_iff (wire := xs) (i := i) (target := n) (ctx := s.context)
      (src := Brotli.ordinary s) (ext := false) (limit := out.length) index).mpr lower
    have stream' : Brotli.Stream s.context (Brotli.ordinary s) false
        (xs.take i ++ xs.drop i) out := by simpa using stream
    have ok := restored p s stream' fit len size (Nat.le_refl _) timely
    obtain ⟨archive,valid,visible⟩ := unpack_iff.mp ok
    exact unpack_iff.mpr ⟨_,extract_iff.mp (Container.monotone (extract_iff.mpr valid) budget),visible⟩

theorem roundtrip (p : Policy) (stream : Brotli.Stream s.context (Brotli.ordinary s) false xs out)
    (fit : n ≤ out.length) (len : out.length < 2^63) (tiny : xs.length+12 < 2^63)
    (budget : out.length ≤ k) :
    unpack p s k (encode s p.profile xs n out.length) = some [out] := by
  have existsCut := cut_exists stream (Nat.le_refl _) fit
  exact (exact_threshold p stream fit len tiny existsCut budget).mpr (Nat.le_refl _)

end RCompress.Container.Two
