import RCompress.Formats.Zstd.Reverse.MergeBlocks

namespace RCompress.Zstd.Backward.Fuse.Wire
open LZ Wave Wave.Joint

abbrev fresh := Search.Wire.fresh

theorem ready {r : Joined.Request} (wide : 0 < r.width) (small : r.source.length ≤ 131072) :
    ReadyQuery (fresh r) := ⟨wide,small,by change (1 : Nat) ≠ 4;decide⟩

theorem emitted {q : Search.Query} {a : Action} {s : Planner}
    (h : ReadyQuery q) (hit : a ∈ choices s q) (old : Tracks)
    (last : Bool) (rule : WindowRule) (past : Bytes) :
    let b := block q old last a
    b.1.Valid 131072 ∧ b.1.last = last ∧
    Part (Group.ctx rule) {old with repeats := q.start} past b.1 q.task.source b.2 ∧
    b.1.bytes.length = (cost q a).1 ∧ replay q a = some q.task.source := by
  cases a with
  | none =>
    exact ⟨select_valid _ h.small,select_last ..,.raw (select_plain ..) h.small,
      Joined.Stored.Wire.plain_cost ..,(Direct.Immediate.optimal h.wide _).2.2⟩
  | some ts =>
    have good := s.good h (coded.mp hit).1
    have ⟨valid,price⟩ := good.deliver h.small h.diff old
    let o := offer {old with repeats := q.start} ts
    have size : o.payload.length ≤ 131072 := price.symm ▸ fits h hit
    have shape : (o.block last).Valid 131072 := by
      simpa [Block.Valid,Group.Offer.block,Block.extent,blockLimit] using size
    exact ⟨shape,rfl,valid rule past last,(Block.length _).trans (congrArg (3+·) price),good.run h.wide⟩

def finalBlock (r : Zstd.Joined.Request) (a : Action) := (block (fresh r) noTracks true a).1

def frame (r : Zstd.Joined.Request) (a : Action) := plainHeader.bytes ++ (finalBlock r a).bytes

def framed (r : Zstd.Joined.Request) (a : Action) := (6+(cost (fresh r) a).1,(cost (fresh r) a).2)

variable {s : Planner} {r : Zstd.Joined.Request} {a : Action} {k : Nat}

theorem envelope (wide : 0 < r.width) (small : r.source.length ≤ 131072) (hit : a ∈ options s (fresh r)) :
    (frame r a).length = (framed r a).1 ∧
    (frame r a).length ≤ 9+r.source.length ∧ replay (fresh r) a = some r.source := by
  have h := emitted (ready wide small) (admitted hit) noTracks true .rfc []
  have len : plainHeader.bytes.length = 6 := by decide +kernel
  have eq : (finalBlock r a).bytes.length = (cost (fresh r) a).1 := h.2.2.2.1
  have top := Nat.le_trans (ceiling (admitted hit)) (select_no_larger true r.source)
  rw [frame,List.length_append,len,eq]
  exact ⟨rfl,by omega,h.2.2.2.2⟩

theorem sound_frame (wide : 0 < r.width) (small : r.source.length ≤ 131072)
    (hit : a ∈ options s (fresh r)) (rule : WindowRule) :
    Stream (Group.profile rule) (frame r a) r.source := by
  obtain ⟨ok,last,part,_⟩ := emitted (ready wide small) (admitted hit) noTracks true rule []
  have header : HeaderSpec ⟨131072,0,none,false⟩ plainHeader.bytes :=
    header_shape.mpr ⟨_,plain_header_valid,plain_header_meaning.symm,rfl⟩
  have wire : BlockStream 131072 [finalBlock r a] (finalBlock r a).bytes :=
    .last (Block.shape_iff.mpr ⟨ok,rfl⟩) last
  have shape := FrameSpec.standard header wire (checksum := none) (tr := []) (by rfl)
  rw [List.append_nil] at shape
  have run : Decoded (Group.ctx rule) noTracks [] [finalBlock r a] r.source (block (fresh r) noTracks true a).2 := by
    simpa only [List.append_nil,finalBlock,fresh,Search.Wire.fresh,noTracks] using Decoded.cons part (.nil _ _)
  have sem := FrameOutput.standard (p := Group.profile rule) (h := ⟨131072,0,none,false⟩)
    (d := emptyDictionary) (cs := none) (by decide : 131072 ≤ httpMax) rfl run
    (.inl rfl) (.inl ⟨rfl,rfl⟩)
  refine ⟨List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le (by decide : 0 < 8) shape.progress),
    [.standard ⟨131072,0,none,false⟩ [finalBlock r a] none],?_,?_⟩
  · simpa [frame] using Series.cons shape Series.empty
  · simpa using RCompress.Joined.cons sem RCompress.Joined.nil

theorem roundtrip (wide : 0 < r.width) (small : r.source.length ≤ 131072)
    (hit : a ∈ options s (fresh r)) (rule : WindowRule) (enough : r.source.length ≤ k) :
    Zstd.decode (Group.profile rule) k (frame r a) = some r.source :=
  (Zstd.decode_iff _ ..).mpr ⟨sound_frame wide small hit rule,enough⟩

theorem refused (wide : 0 < r.width) (small : r.source.length ≤ 131072)
    (hit : a ∈ options s (fresh r)) (rule : WindowRule) (short : k < r.source.length) :
    Zstd.decode (Group.profile rule) k (frame r a) = none := by
  cases eq : Zstd.decode (Group.profile rule) k (frame r a) with
  | none => rfl
  | some ys =>
    have ⟨valid,len⟩ := (Zstd.decode_iff _ ..).mp eq
    have same := roundtrip wide small hit rule (Nat.le_refl _)
    have other := (Zstd.decode_iff _ ..).mpr ⟨valid,Nat.le_trans len (Nat.le_of_lt short)⟩
    have := Option.some.inj (other.symm.trans same)
    subst ys
    omega

theorem price_iff {p : Price} (wide : 0 < r.width) (small : r.source.length ≤ 131072)
    (other : Search.Solver) :
    p ∈ (options s (fresh r)).map (framed r) ↔
    p ∈ (Search.Wire.options other (fresh r)).map (Search.Wire.framed r) := by
  let shift (x : Price) : Price := (6+x.1,x.2)
  change p ∈ (options s (fresh r)).map (shift ∘ cost (fresh r)) ↔
    p ∈ (Search.Wire.options other (fresh r)).map (shift ∘ Search.Wire.fee (fresh r))
  rw [← List.map_map,← List.map_map,List.mem_map,List.mem_map]
  simp only [equal (e := s) (ready wide small) other]

theorem frame_frontier {p : Price} (wide : 0 < r.width) (small : r.source.length ≤ 131072)
    (full : r.work.Full) :
    p ∈ (options s (fresh r)).map (framed r) ↔ Project.Minimal (Search.Wire.FramePrice r) p :=
  (price_iff wide small Search.baseline).trans (Search.Wire.frame_frontier wide small full)

end RCompress.Zstd.Backward.Fuse.Wire
