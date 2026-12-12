import RCompress.Formats.Container.Archive
import RCompress.Formats.Container.Store
import RCompress.Algorithms.TileSearch

namespace RCompress.Container

theorem Channel.single {ctx src ext} {xs out : Bytes} {k : Nat}
    (ok : Brotli.Stream ctx src ext xs out) (cap : out.length ≤ k) :
    ∃ t, Cut k (init ctx src ext) xs out.length t out ∧ t.Closed := by
  let c := Brotli.Resume.start ctx src ext
  let dest := c.feed k xs
  have valid : dest.finish = some out := Brotli.Resume.decode_iff.mpr ⟨cap,ok⟩
  have budget : c.stage.demand ≤ k := Nat.zero_le _
  have step := (Brotli.Resume.delivered_iff (input := xs) budget).mp
    (Brotli.Resume.fastFeed_eq c k xs)
  refine ⟨⟨dest,out.length⟩,⟨budget,step,(Nat.zero_add _).symm,?_⟩,⟨_,valid,rfl⟩⟩
  obtain ⟨h,r,eq,_,rfl⟩ := Brotli.Resume.end_iff.mp valid
  change dest.Portion 0 _ _
  rw [eq]
  exact ⟨_,.inl ⟨by simp [Brotli.Resume.Stage.produced],rfl⟩,
    by simp [Brotli.Resume.Stage.buffer];exact (List.take_of_length_le (by simp)).symm⟩

namespace Store

def archive (xs : Bytes) : Archive := ⟨[⟨5,5,false,xs⟩],[]⟩

def plain (codec : Codec) (input : Bytes) :=
  Piece.item {header with codec} input

def wrap (p : Profile) (codec : Codec) (input : Bytes) :=
  Frame.put (p.convention.encode false) [plain codec input]

def wrapper (p : Profile) (codec : Codec) (input : Bytes) : Frame :=
  ⟨p.convention.encode false,[Chunk.make (plain codec input)]⟩

variable {p : Policy} {s : Brotli.Standard} {k : Nat} {xs wire : Bytes} {codec : Codec}

theorem wrap_structure (prof : Profile) (valid : codec.Valid)
    (fit : (plain codec wire).put.length < 2^63) :
    Structure prof (wrapper prof codec wire) (wrap prof codec wire) := by
  have flag := prof.convention.inverse false
  have writable : ∀ v ∈ [plain codec wire], Chunk.Writable v := by
    intro v mem
    rw [List.mem_singleton.mp mem]
    exact ⟨Piece.item_valid (h := {header with codec}) ⟨header_ok.1,valid⟩ _,fit⟩
  refine ⟨Frame.parse_iff.mp (Frame.roundtrip flag.2 writable),?_⟩
  have mode : prof.convention.footer (wrapper prof codec wire).flags = false := flag.1
  simp only [Layout,mode]
  refine ⟨⟨Parts.whole .empty,?_⟩,Closing.compact ?_⟩
  · change Borders .other [.part .whole]
    simp [Borders,Adjacent]
  · intro c mem
    change c ∈ [Located.mk 5 (Chunk.make (plain codec wire))] at mem
    rw [List.mem_singleton.mp mem]
    trivial

theorem single {live : Live} (layout : Structure p.profile (wrapper p.profile codec wire)
    (wrap p.profile codec wire))
    (ok : Decode p s {} 5 header.kind none k wire codec live xs) (stop : Stopped live) :
    Represents p s k (wrap p.profile codec wire) (archive xs) := by
  let c : Content := ⟨5,{header with codec},xs⟩
  let ready := Collection.complete {} c (c.whole ⟨false,none⟩)
  have add : Collection.Accepts p.key {} c ready := .whole (flags := ⟨false,none⟩)
    rfl rfl (show True from trivial)
  refine ⟨_,⟨ready,live⟩,k-xs.length,layout,?_,⟨stop,rfl,Or.inl rfl⟩,rfl⟩
  change Run p s {} k [Located.mk 5 (Chunk.make (plain codec wire))] _ _
  exact .cons (Transition.item (h := {header with codec}) ok add) .nil

theorem compact_roundtrip (p : Policy) (s : Brotli.Standard)
    (fit : xs.length + 3 < 2^63) (cap : xs.length ≤ k) :
    extract p s k (compact p.profile xs) = some (archive xs) :=
  extract_iff.mpr (single (codec := .raw) (wire := xs) (compact_valid _ fit)
    (.raw trivial cap) trivial)

theorem complete_roundtrip (p : Policy) (s : Brotli.Standard)
    (fit : xs.length + 54 < 2^63) (cap : xs.length ≤ k) :
    extract p s k (complete p.profile xs) = some (archive xs) := by
  let c : Content := ⟨5,header,xs⟩
  let ready := Collection.complete {} c (c.whole ⟨false,none⟩)
  have add : Collection.Accepts p.key {} c ready := .whole (flags := ⟨false,none⟩)
    rfl rfl (show True from trivial)
  apply extract_iff.mpr
  refine ⟨_,⟨ready,none⟩,k-xs.length,complete_valid _ fit,?_,⟨trivial,rfl,Or.inl rfl⟩,rfl⟩
  rw [Builder.layout]
  exact .cons (Transition.item (h := header) (.raw trivial cap) add)
    (.cons (.directory trivial) (.cons (.footer trivial) .nil))

theorem br_roundtrip (p : Policy) (s : Brotli.Standard)
    (stream : Brotli.Stream s.context (Brotli.ordinary s) false wire xs)
    (fit : (plain (.br xs.length) wire).put.length < 2^63) (len : xs.length < 2^63)
    (cap : xs.length ≤ k) :
    extract p s k (wrap p.profile (.br xs.length) wire) = some (archive xs) := by
  obtain ⟨t,cut,stopped⟩ := Channel.single stream cap
  have dec : Decode p s {} 5 header.kind none k wire (.br xs.length)
      (some ⟨t,false⟩) xs := .compressed (.brotli trivial) cut
  exact extract_iff.mpr (single (wrap_structure p.profile len fit) dec stopped)

end Store
end RCompress.Container
