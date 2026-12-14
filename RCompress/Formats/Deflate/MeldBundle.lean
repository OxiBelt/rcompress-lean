import RCompress.Cost.MeldPrice

namespace RCompress.Deflate.Collect
open Wire

/-- Three views of one joined field. The wrappers carry no
    filenames or extra metadata from the input members. -/
structure Bundle where
  field : Bytes
  gzipBytes : Bytes
  zlibBytes : Bytes
  info : Inspect.Data
  header : Zlib.Header

def wrap (level : Nat) (fs : List Entry) (body : Bytes) : Bundle :=
  let info := summary fs
  let h := opening fs level
  ⟨body,Repack.gFrame info body,Inspect.bodyFor h none info body,info,h⟩

def reframe (level k : Nat) (bs : Bytes) :=
  (file k bs).map fun fs => wrap level fs (raw fs)

def render (level : Nat) (fs : List Entry) (q : Splice.Align.Quote) :=
  (Splice.Align.send (chunks fs) q).map (wrap level fs)

structure Correct (k : Nat) (input : Bytes) (b : Bundle) (x : Bytes) : Prop where
  original : Gzip.decode k input = some x
  raw : inflate k b.field = some x
  member : Gzip.Member x b.gzipBytes
  gzip : Gzip.decode k b.gzipBytes = some x
  zlib : Zlib.decode none k b.zlibBytes = some x
  info : b.info = Inspect.data x
  sizeG : b.gzipBytes.length = b.field.length+18
  sizeZ : b.zlibBytes.length = b.field.length+6
  header : b.header.Valid
  wire : Stream .complete b.header.window [] x b.field
  minimal : ∀ z : Zlib.Header, ∀ h y, Stream .complete z.window h y b.field →
    b.header.info ≤ z.info ∧ b.header.window ≤ z.window

variable {fs : List Entry} {x bs payload : Bytes} {k : Nat} {q : Splice.Align.Quote} {b : Bundle}

theorem certified (input : file k bs = some fs) (ok : Series fs x bs) (len : x.length ≤ k)
    (valid : Encoded fs x payload) (level : Nat) : Correct k bs (wrap level fs payload) x := by
  obtain ⟨ne,_⟩ := file_iff.mp input
  obtain ⟨g,z⟩ := valid.wrappers ok level
  obtain ⟨head,accepted,least⟩ := valid.minimum level
  exact ⟨Gzip.decode_iff.mpr ⟨len,ne,ok.input⟩,inflate_iff.mpr ⟨len,valid.raw⟩,g,
    Gzip.decode_iff.mpr ⟨len,g.file⟩,Zlib.decode_iff.mpr ⟨len,z⟩,ok.info,
    gzip_size ..,zlib_size ..,head,accepted,least⟩

theorem correct {level : Nat} (hit : reframe level k bs = some b) :
    ∃ x fs, Correct k bs b x ∧ file k bs = some fs ∧
      b.gzipBytes.length+18*(fs.length-1) ≤ bs.length ∧
      b.zlibBytes.length+18*(fs.length-1)+12 ≤ bs.length := by
  obtain ⟨_,got,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨ne,x,ok,bound⟩ := file_iff.mp got
  exact ⟨x,_,certified got ok bound (ok.raw ne) level,got,saving ok ne level⟩

theorem allRoutes (hit : file k bs = some fs) (mem : q ∈ Splice.Align.routes (chunks fs))
    (level : Nat) :
    ∃ b x, render level fs q = some b ∧ Correct k bs b x ∧ b.field.length = q.score.bytes ∧
      b.gzipBytes.length+13*(fs.length-1) ≤ bs.length ∧
      b.zlibBytes.length+13*(fs.length-1)+12 ≤ bs.length := by
  obtain ⟨ne,x,ok,limit⟩ := file_iff.mp hit
  obtain ⟨payload,done,valid,size⟩ := ok.scheduled ne mem
  have budget := (everyRoute ok ne mem).2
  have proof := certified hit ok limit valid level
  refine ⟨_,_,by rw [render,done];exact Option.map_some ..,proof,size,?_,?_⟩
  · rw [proof.sizeG];change payload.length+_+_ ≤ _;omega
  · rw [proof.sizeZ];change payload.length+_+_+_ ≤ _;omega

theorem complete (level k : Nat) (bs : Bytes) :
    (∃ pair, reframe level k bs = some pair) ↔ ∃ x, Gzip.decode k bs = some x := by
  rw [← admission]
  cases e : file k bs <;> simp [reframe,e]

end RCompress.Deflate.Collect
