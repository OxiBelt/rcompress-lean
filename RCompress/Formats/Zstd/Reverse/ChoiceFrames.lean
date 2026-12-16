import RCompress.Formats.Zstd.Reverse.ChoiceBlocks

namespace RCompress.Zstd.Backward.Search.Wire
open LZ LZ.Wave LZ.Wave.Joint

def fresh (r : Zstd.Joined.Request) : Query := ⟨r,Zstd.initial⟩

def block (r : Zstd.Joined.Request) (a : Action) := (emit (fresh r) noTracks true a).1

def frame (r : Zstd.Joined.Request) (a : Action) := plainHeader.bytes ++ (block r a).bytes

def framed (r : Zstd.Joined.Request) (a : Action) := (6+(fee (fresh r) a).1,(fee (fresh r) a).2)

variable {s : Solver} {r : Zstd.Joined.Request} {a : Action} {k : Nat}

theorem envelope (wide : 0 < r.width) (small : r.source.length ≤ 131072) (hit : a ∈ options s (fresh r)) :
    (frame r a).length = (framed r a).1 ∧
    (frame r a).length ≤ 9+r.source.length ∧ direct (fresh r) a = some r.source := by
  have h := emitted wide small (admitted hit) noTracks true .rfc []
  have len : plainHeader.bytes.length = 6 := by decide +kernel
  have eq : (block r a).bytes.length = (fee (fresh r) a).1 := h.2.2.2.1
  have top := Nat.le_trans (ceiling (admitted hit)) (select_no_larger true r.source)
  rw [frame,List.length_append,len,eq]
  exact ⟨rfl,by omega,h.2.2.2.2⟩

theorem sound_frame (wide : 0 < r.width) (small : r.source.length ≤ 131072)
    (hit : a ∈ options s (fresh r)) (rule : WindowRule) :
    Stream (Group.profile rule) (frame r a) r.source := by
  obtain ⟨ok,last,part,_⟩ := emitted wide small (admitted hit) noTracks true rule []
  have header : HeaderSpec ⟨131072,0,none,false⟩ plainHeader.bytes :=
    header_shape.mpr ⟨_,plain_header_valid,plain_header_meaning.symm,rfl⟩
  have wire : BlockStream 131072 [block r a] (block r a).bytes :=
    .last (Block.shape_iff.mpr ⟨ok,rfl⟩) last
  have shape := FrameSpec.standard header wire (checksum := none) (tr := []) (by rfl)
  rw [List.append_nil] at shape
  have run : Decoded (Group.ctx rule) noTracks [] [block r a] r.source (emit (fresh r) noTracks true a).2 := by
    simpa only [List.append_nil,block,fresh,noTracks] using Decoded.cons part (.nil _ _)
  have sem := FrameOutput.standard (p := Group.profile rule) (h := ⟨131072,0,none,false⟩)
    (d := emptyDictionary) (cs := none) (by decide : 131072 ≤ httpMax) rfl run
    (.inl rfl) (.inl ⟨rfl,rfl⟩)
  refine ⟨List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le (by decide : 0 < 8) shape.progress),
    [.standard ⟨131072,0,none,false⟩ [block r a] none],?_,?_⟩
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

def FramePrice (r : Zstd.Joined.Request) (p : Price) :=
  ∃ q, Available (fresh r) r.work.domain q ∧ p = (6+q.1,q.2)

theorem frame_frontier {p : Price} (wide : 0 < r.width) (small : r.source.length ≤ 131072)
    (all : r.work.Full) :
    p ∈ (options s (fresh r)).map (framed r) ↔ Project.Minimal (FramePrice r) p := by
  constructor
  · intro hit
    obtain ⟨x,mem,rfl⟩ := List.mem_map.mp hit
    have base := (frontier (s := s) (q := fee (fresh r) x) (fun _ h => h) (s.full wide small all) wide small).mp
      (List.mem_map.mpr ⟨x,mem,rfl⟩)
    refine ⟨⟨_,base.1,rfl⟩,?_⟩
    rintro q ⟨z,available,rfl⟩ le
    have low : Under z (fee (fresh r) x) := ⟨Nat.le_of_add_le_add_left le.1,le.2⟩
    rw [base.2 z available low];rfl
  · rintro ⟨⟨q,ok,rfl⟩,best⟩
    have minimal : Project.Minimal (Available (fresh r) r.work.domain) q := by
      refine ⟨ok,?_⟩
      intro z legal low
      have eq := best _ ⟨z,legal,rfl⟩ ⟨Nat.add_le_add_left low.1 6,low.2⟩
      simp only [Prod.mk.injEq] at eq
      exact Prod.ext (Nat.add_left_cancel eq.1) eq.2
    obtain ⟨x,mem,rfl⟩ := List.mem_map.mp ((frontier (s := s) (r := fresh r) (fun _ h => h) (s.full wide small all) wide small).mpr minimal)
    exact List.mem_map.mpr ⟨x,mem,rfl⟩

end RCompress.Zstd.Backward.Search.Wire
