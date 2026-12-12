import RCompress.Algorithms.BrotliCut

namespace RCompress.Container.Two

def empty : Flags := ⟨false,none⟩
def first (n : Nat) : Header := ⟨.data .first empty,.br n⟩
def last (n : Nat) : Header := ⟨.data .last empty,.keep n⟩

def pieces (a b : Bytes) (n m : Nat) := [Piece.item (first n) a,Piece.item (last m) b]

def emit (p : Profile) (a b : Bytes) (n m : Nat) :=
  Frame.put (p.convention.encode false) (pieces a b n m)

def frame (p : Profile) (a b : Bytes) (n m : Nat) : Frame :=
  ⟨p.convention.encode false,(pieces a b n m).map Chunk.make⟩

def pos (a : Bytes) (n : Nat) := 5+(Chunk.make (Piece.item (first n) a)).size

def fst (a : Bytes) (n : Nat) : Located := ⟨5,Chunk.make (Piece.item (first n) a)⟩
def snd (a b : Bytes) (n m : Nat) : Located :=
  ⟨pos a n,Chunk.make (Piece.item (last m) b)⟩

variable {n m k : Nat} {a b out : Bytes} {p : Policy} {s : Brotli.Standard}

theorem ready (prof : Profile) (left : n < 2^63) (right : m < 2^63)
    (size : a.length+b.length+12 < 2^63) :
    Structure prof (frame prof a b n m) (emit prof a b n m) := by
  have written : ∀ v ∈ pieces a b n m, Chunk.Writable v := by
    intro v mem
    rcases List.mem_cons.mp mem with eq | tail
    · subst v
      have width := (Wire.Varint.accepts_put left).2
      have valid : (first n).Valid := ⟨by simp [first,Kind.Valid,empty,Flags.Valid],left⟩
      refine ⟨Piece.item_valid valid _,?_⟩
      change ([2,2] ++ (Wire.Varint.put n ++ [0]) ++ a).length < 2^63
      simp;omega
    · rw [List.mem_singleton.mp tail]
      have width := (Wire.Varint.accepts_put right).2
      have valid : (last m).Valid := ⟨by simp [last,Kind.Valid,empty,Flags.Valid],right⟩
      refine ⟨Piece.item_valid valid _,?_⟩
      change ([5,1] ++ (Wire.Varint.put m ++ [0]) ++ b).length < 2^63
      simp;omega
  have flag := prof.convention.inverse false
  refine ⟨Frame.parse_iff.mp (Frame.roundtrip flag.2 written),?_⟩
  have mode : prof.convention.footer (frame prof a b n m).flags = false := flag.1
  have loc : (frame prof a b n m).entries = [fst a n,snd a b n m] := rfl
  simp only [Layout,mode,loc]
  refine ⟨⟨Parts.first (.last .empty),?_⟩,Closing.compact ?_⟩
  · change Borders .other [.part .first,.part .last]
    simp [Borders,Adjacent]
  · intro c mem
    rcases List.mem_cons.mp mem with rfl | tail
    · trivial
    · rw [List.mem_singleton.mp tail]; trivial

theorem restored (p : Policy) (s : Brotli.Standard)
    (stream : Brotli.Stream s.context (Brotli.ordinary s) false (a ++ b) out)
    (fit : n ≤ out.length) (lo : out.length < 2^63) (small : a.length+b.length+12 < 2^63)
    (budget : out.length ≤ k)
    (timely : ((Brotli.Resume.start s.context (Brotli.ordinary s) false).feed k a).available n = true) :
    unpack p s k (emit p.profile a b n (out.length-n)) = some [out] := by
  obtain ⟨u,v,one,two,done⟩ := Channel.split stream budget fit timely
  let x := out.take n
  let y := out.drop n
  let m := out.length-n
  let head : Content := ⟨5,first n,x⟩
  let tail : Content := ⟨pos a n,last m,y⟩
  let d : Draft := ⟨5,false,[x]⟩
  let live : Active := ⟨u,false⟩
  let mid : Machine := ⟨Collection.beginPart {} head empty,some live⟩
  let resource : Resource := ⟨5,pos a n,false,d.bytes ++ y⟩
  let final : Machine := ⟨mid.collected.complete tail resource,some ⟨v,false⟩⟩
  have dec : Decode p s {} 5 (first n).kind none k a (.br n) (some live) x :=
    .compressed (.brotli trivial) one
  have add : Collection.Accepts p.key {} head mid.collected :=
    .first (flags := empty) rfl rfl
  have step1 : Transition p s {} k (fst a n).offset (fst a n).chunk.value mid (k-x.length) :=
    .item (h := first n) dec add
  have num : k-x.length+u.sent = k := by
    have count := one.amount.1
    have sent := one.2.2.1
    change u.sent = 0+n at sent
    unfold x;omega
  have later : Decode p s mid.collected.bank (pos a n) (last m).kind mid.live (k-x.length)
      b (.keep m) final.live y := by
    apply Decode.compressed (ch := u) (n := m) (dest := v)
    · exact .keep (a := live) (by simp [canKeep,last,Kind.repeatOnly])
    · rw [num];exact two
  have collect : Collection.Accepts p.key mid.collected tail final.collected :=
    .last (flags := empty) (d := d) rfl rfl (show True from trivial)
  have step2 : Transition p s mid (k-x.length) (snd a b n m).offset (snd a b n m).chunk.value
      final (k-x.length-y.length) := .item (h := last m) later collect
  apply unpack_iff.mpr
  refine ⟨final.exported,⟨frame p.profile a b n m,final,_,ready _ (by omega) (by unfold m;omega)
    small,.cons step1 (.cons step2 .nil),⟨done,rfl,Or.inl rfl⟩,rfl⟩,?_⟩
  change [d.bytes ++ y] = [out]
  simp [d,Draft.bytes,x,y]

end RCompress.Container.Two
