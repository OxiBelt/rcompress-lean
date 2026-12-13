import RCompress.Formats.Zstd.StreamSeries

namespace RCompress.Zstd.HTTP

/-- The RFC 9659 content-coding window, in the binary units of the
    descriptor. Every other dictionary and distance choice is unchanged. -/
def restrict (p : Policy) := {p with maxWindow := httpMax}

def permitted : Frame → Prop
  | .skip .. => True
  | .standard h .. => httpHeader h

def Fits (xs : Bytes) := ∃ fs, Series fs xs ∧ ∀ frame ∈ fs, permitted frame

variable {p : Policy} {xs ys : Bytes} {fs : List Frame} {f : Frame}

/-- A byte comparison suffices on frames with a window descriptor.
    The single-segment test can also skip the optional +256 bias. -/
def gate (r : RawHeader) : Bool :=
  if r.desc.single then decide (r.size ≤ httpMax) else decide (r.wd ≤ 104)

theorem threshold {wd : Nat} (bound : wd < 256) :
    windowSize wd ≤ httpMax ↔ wd ≤ 104 := by
  have all : ∀ i : Fin 256, windowSize i.val ≤ httpMax ↔ i.val ≤ 104 := by decide +kernel
  exact all ⟨_,bound⟩

theorem gate_iff {r : RawHeader} (valid : r.Valid) :
    gate r = true ↔ httpHeader r.meaning := by
  simp only [gate,httpHeader,RawHeader.meaning]
  split
  next on =>
    simp only [decide_eq_true_eq]
    split
    next bias =>
      have size := valid.2.2.2
      rw [bias] at size;unfold httpMax;omega
    · rfl
  next off =>
    have room := valid.2.1
    rw [Descriptor.windowBytes,ite_eq_right off] at room
    rw [decide_eq_true_eq,threshold room]

theorem atFrame (wide : httpMax ≤ p.maxWindow) :
    FrameOutput (restrict p) f ys ↔ FrameOutput p f ys ∧ permitted f := by
  constructor
  · intro ok
    cases ok with
    | skip => exact ⟨.skip ..,trivial⟩
    | standard cap choose run size check =>
      exact ⟨.standard (Nat.le_trans cap wide) choose run size check,cap⟩
  · rintro ⟨ok,allowed⟩
    cases ok with
    | skip => exact .skip ..
    | standard _ choose run size check => exact .standard allowed choose run size check

theorem allFrames (wide : httpMax ≤ p.maxWindow) :
    Joined (FrameOutput (restrict p)) fs ys ↔
      Joined (FrameOutput p) fs ys ∧ ∀ frame ∈ fs, permitted frame := by
  constructor
  · intro ok
    induction ok with
    | nil => exact ⟨.nil,by simp⟩
    | cons head _ tail =>
      obtain ⟨first,win⟩ := (atFrame wide).mp head
      exact ⟨.cons first tail.1,List.forall_mem_cons.mpr ⟨win,tail.2⟩⟩
  · rintro ⟨ok,valid⟩
    induction ok with
    | nil => exact .nil
    | cons head _ tail =>
      obtain ⟨allowed,next⟩ := List.forall_mem_cons.mp valid
      exact .cons ((atFrame wide).mpr ⟨head,allowed⟩) (tail next)

theorem streams (wide : httpMax ≤ p.maxWindow) :
    Stream (restrict p) xs ys ↔ Stream p xs ys ∧ Fits xs := by
  constructor
  · rintro ⟨ne,fs,wire,join⟩
    obtain ⟨all,ok⟩ := (allFrames wide).mp join
    exact ⟨⟨ne,_,wire,all⟩,_,wire,ok⟩
  · rintro ⟨⟨ne,fs,wire,join⟩,gs,other,ok⟩
    have eq := Option.some.inj ((series_iff.mpr wire).symm.trans (series_iff.mpr other))
    subst gs
    exact ⟨ne,fs,wire,(allFrames wide).mpr ⟨join,ok⟩⟩

theorem packets (wide : httpMax ≤ p.maxWindow) (k : Nat) (parts : List Bytes) :
    Incremental.file (restrict p) k parts = some ys ↔
      Incremental.file p k parts = some ys ∧ Fits parts.flatten := by
  rw [Incremental.file_eq,Incremental.file_eq,decode_iff,decode_iff,streams wide];grind

def emptyFrame (wd : UInt8) : Bytes := magic ++ [0,wd,1,0,0]

theorem boundary :
    decode http 0 (emptyFrame 104) = some [] ∧
    decode http 0 (emptyFrame 105) = none ∧
    decode {http with maxWindow := 9437184} 0 (emptyFrame 105) = some [] := by decide +kernel

end RCompress.Zstd.HTTP
