import RCompress.Formats.Zstd.StreamClose

namespace RCompress.Zstd.Incremental
open Wire LZ SplitReplay

def running (h : Header) (src : Sources) (tracks : Tracks) (ring : Ring) (prefixData : Bytes) :
    Session := ⟨h,src,tracks,ring,prefixData.length,digest h prefixData⟩

def nextMode (h : Header) (src : Sources) (ring : Ring) (pre : Bytes)
    (last : Bool) (data : Bytes) (tracks : Tracks) :=
  if last then close h (pre++data).length (digest h (pre++data))
  else some (.payload (running h src tracks (ring.bulk src.ceiling data.toArray) (pre++data)))

variable {p : Policy} {h : Header} {src : Sources} {ring : Ring} {pre xs out : Bytes}
  {s : Tracks} {k : Nat}

theorem partBound {c : Context} {b : Block} {t : Tracks} (ok : Part c s pre b out t) :
    out.length ≤ 131072 := by
  cases ok with
  | raw _ limit | coded _ _ _ _ _ limit => exact Nat.le_trans limit (Nat.min_le_right ..)

theorem advance_eq (h : Header) (src : Sources) (ring : Ring) (pre data : Bytes)
    (s t : Tracks) (last : Bool) :
    advance (running h src s ring pre) last data.toArray t =
      nextMode h src ring pre last data t := by
  simp only [advance,running,nextMode,List.size_toArray,joined,List.length_append]

theorem produce_eq (ok : ring.Growing src.ceiling pre) (s : Tracks) (h : Header)
    (b : Block) (k : Nat) :
    produce k (running h src s ring pre) b =
      (part src.ctx s pre k b).bind fun (ys,t) =>
        (nextMode h src ring pre b.last ys t).map (fun mode => (State.mk (k-ys.length) mode,ys)) := by
  rw [produce]
  simp only [show (running h src s ring pre).src = src from rfl,
    show (running h src s ring pre).ring = ring from rfl,
    show (running h src s ring pre).tracks = s from rfl,
    show (running h src s ring pre).position = pre.length from rfl,SplitReplay.exact ok]
  cases got : part src.ctx s pre k b with
  | none => rfl
  | some value =>
    obtain ⟨ys,t⟩ := value
    obtain ⟨step,small⟩ := part_iff.mp got
    have le := Nat.le_min.mpr ⟨small,partBound step⟩
    simp only [Option.bind_eq_bind,Option.map_some,Option.bind_some,List.size_toArray,le,↓reduceIte,
      advance_eq]
    cases nextMode h src ring pre b.last ys t <;> rfl

theorem block_prefix {w : Nat} {b : Block} {rest : Bytes} :
    Block.read w xs = some (b,rest) ↔ ∃ a, Block.Shape w b a ∧ xs = a++rest := by
  rw [Block.read_iff]
  simp [Block.shape_iff,and_assoc]

theorem blockStep (ok : ring.Growing src.ceiling pre) :
    consume p k (.payload (running h src s ring pre)) xs = some out ↔
      ∃ b a tail ys t z, Block.Shape h.window b a ∧ xs = a++tail ∧
      Part src.ctx s pre b ys t ∧ ys.length ≤ k ∧
      ((nextMode h src ring pre b.last ys t).bind fun mode =>
        consume p (k-ys.length) mode tail) = some z ∧ out = ys++z := by
  rw [event (.inl rfl)]
  simp only [scanner,Scanner.right_eq,Scanner.left_eq,Scanner.filter_iff,
    show (running h src s ring pre).header = h from rfl,block_eq]
  constructor
  · rintro ⟨state,ys,tail,z,⟨b,read,produced⟩,next,rfl⟩
    obtain ⟨a,shape,eq⟩ := block_prefix.mp read
    rw [produce_eq ok s h] at produced
    obtain ⟨⟨_,t⟩,part,nextModeEq⟩ := Option.bind_eq_some_iff.mp produced
    obtain ⟨mode,step,eqOut⟩ := Option.map_eq_some_iff.mp nextModeEq
    cases eqOut
    obtain ⟨act,len⟩ := part_iff.mp part
    exact ⟨b,a,tail,_,t,z,shape,eq,act,len,Option.bind_eq_some_iff.mpr ⟨mode,step,next⟩,rfl⟩
  · rintro ⟨b,a,tail,ys,t,z,shape,eq,act,len,more,rfl⟩
    obtain ⟨mode,step,next⟩ := Option.bind_eq_some_iff.mp more
    refine ⟨⟨k-ys.length,mode⟩,ys,tail,z,⟨b,block_prefix.mpr ⟨a,shape,eq⟩,?_⟩,next,rfl⟩
    rw [produce_eq ok s h,part_iff.mpr ⟨act,len⟩,Option.bind_some]
    exact Option.map_eq_some_iff.mpr ⟨mode,step,rfl⟩

end RCompress.Zstd.Incremental
