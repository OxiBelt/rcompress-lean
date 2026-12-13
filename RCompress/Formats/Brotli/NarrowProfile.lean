import RCompress.Formats.Brotli.ProfileFeed
import RCompress.Formats.Brotli.NarrowRead

namespace RCompress.Brotli.Narrow
open Wire Resume

def profile : Profile := ⟨permits,next,next_iff⟩
def decode := profile.decode

def StandardStage : Stage → Prop
  | .start _ _ ext => ext = false
  | .head e _ | .payload e .. | .body e .. => e.large = false
  | .done .. => True

variable {ctx : ContextTables} {src : Sources} {xs out : Bytes} {s t : Stage} {pos k : Nat}
  {bs : Bits} {h : History}

theorem normal_coding : Bounded.codingAt 31 false = coding false := by
  rw [Bounded.wide_eq]
  simp only [Bounded.wide,Bounded.codingAt,Bounded.publish,Bounded.fused,Bool.not_false,↓reduceIte]

theorem normal_step (ok : StandardStage s) (step : Step pos s t bs) :
    permits s t ∧ StandardStage t := by
  cases step with
  | @init ctx src ext w a head =>
    change ext = false at ok
    subst ext
    have valid := window_valid ((window false).run_append head [])
    have norm : w.large = false ∧ w.bits ≤ 24 := by
      unfold Window.Valid at valid
      split at valid
      · simp at valid
      next h => exact ⟨Bool.eq_false_iff.mpr h,valid.2⟩
    exact ⟨(cap w).mpr (Nat.le_trans norm.2 (by decide)),norm.1⟩
  | @codes e h last c cats n a valid =>
    have got := (coding e.large).run_append valid []
    change e.large = false at ok
    rw [ok] at got
    have narrow := got
    rw [← normal_coding] at narrow
    exact ⟨((coding_iff ..).mp narrow).2,ok⟩
  | head | issue => exact ⟨True.intro,ok⟩
  | @empty _ _ last | @skip _ _ last | @raw _ _ last | @close _ _ last =>
    cases last
    · exact ⟨True.intro,ok⟩
    · exact ⟨True.intro,True.intro⟩

theorem all_ordinary (ok : StandardStage s) (run : Resume.Run pos s h bs) :
    profile.Path pos s h bs := by
  induction run with
  | stop => exact .stop
  | next first _ ih =>
    obtain ⟨allowed,norm⟩ := normal_step ok first
    exact .move first allowed (ih norm)

theorem agrees_standard (ctx : ContextTables) (src : Sources) (k : Nat) (xs : Bytes) :
    decode ctx src false k xs = Brotli.decode ctx src false k xs := by
  apply Option.ext
  intro out
  constructor
  · exact Profile.preserved
  · intro accepted
    obtain ⟨limit,valid⟩ := Brotli.decode_iff.mp accepted
    obtain ⟨hist,data,run,eq,word⟩ := stream_iff.mp valid
    exact Profile.decode_iff.mpr ⟨limit,hist,data,all_ordinary rfl run,eq,word⟩

inductive Result where
  | decoded (data : Bytes)
  | outside (data : Bytes)
  | refused
  deriving BEq, Repr

/-- Reference classifier. Re-run the full model only to distinguish
    policy exclusions from failures under the same output budget. -/
def classify (ctx : ContextTables) (src : Sources) (k : Nat) (xs : Bytes) : Result :=
  match decode ctx src true k xs with
  | some data => .decoded data
  | none =>
    match Brotli.decode ctx src true k xs with
    | some data => .outside data
    | none => .refused

theorem outside_iff : classify ctx src k xs = .outside out ↔
    Brotli.decode ctx src true k xs = some out ∧ ¬profile.Valid ctx src true xs out := by
  constructor
  · intro hit
    unfold classify at hit
    split at hit
    · contradiction
    next fail =>
      split at hit
      next yes =>
        cases hit
        exact ⟨yes,fun path => by
          have := Profile.decode_iff.mpr ⟨(Brotli.decode_iff.mp yes).1,path⟩
          cases fail.symm.trans this⟩
      next => contradiction
  · rintro ⟨full,notFit⟩
    unfold classify
    split
    next hit =>
      have same := Profile.preserved hit
      rw [full] at same
      cases same
      exact False.elim (notFit (Profile.decode_iff.mp hit).2)
    next => rw [full]

end RCompress.Brotli.Narrow
