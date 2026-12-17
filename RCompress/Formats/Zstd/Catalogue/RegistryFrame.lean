import RCompress.Formats.Zstd.Catalogue.ValidatedStore

namespace RCompress.Zstd.Catalogue

inductive Delivers (c : Contract) (es : List Entry) : Frame → Bytes → Prop where
  | skip (tag payload) : Delivers c es (.skip tag payload) []
  | standard {h : Header} {blocks digest d out last} :
    h.window ≤ c.window → Resolves c es h.dictionary d →
    Decoded ⟨h.window,d.content,c.rule⟩ d.tracks [] blocks out last →
    lengthOK h.content out.length → Check out h.checksum digest →
    Delivers c es (.standard h blocks digest) out

variable {c : Contract} {es : List Entry} {s : Store c} {f : Frame} {out : Bytes}

theorem frameIff (hit : provision c es = .ok s) :
    FrameOutput s.settings f out ↔ Delivers c es f out := by
  have book := provisionIff.mp hit
  constructor
  · intro run
    cases run with
    | skip => exact .skip ..
    | standard win source result len valid =>
      exact .standard win ((selectIff book).mp source) result len valid
  · intro run
    cases run with
    | skip => exact .skip ..
    | standard win source result len valid =>
      exact .standard win ((selectIff book).mpr source) result len valid

theorem decodeFrameIff (hit : provision c es = .ok s) (k : Nat) :
    decodeFrame s.settings k f = some out ↔ Delivers c es f out ∧ out.length ≤ k := by
  rw [frame_exact,frameIff hit]

theorem cannotGuess {h : Header} {bs cs} (hit : provision c es = .ok s)
    (named : h.dictionary ≠ 0) (notListed : h.dictionary ∉ es.map Entry.slot) (k : Nat) :
    decodeFrame s.settings k (.standard h bs cs) = none := by
  cases read : decodeFrame s.settings k (.standard h bs cs) with
  | none => rfl
  | some bytes =>
    obtain ⟨run,_⟩ := (decodeFrameIff hit k).mp read
    cases run with
    | standard _ supplied =>
      rcases supplied with ⟨entry,mem,eq,_⟩|other
      · exact False.elim (notListed (List.mem_map.mpr ⟨entry,mem,eq⟩))
      · exact False.elim (named other.1)

end RCompress.Zstd.Catalogue
