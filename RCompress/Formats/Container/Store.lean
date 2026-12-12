import RCompress.Formats.Container.Builder

namespace RCompress.Container.Store
open Wire SelfSize

def header : Header := ⟨.data .whole ⟨false,none⟩,.raw⟩

def piece (xs : Bytes) := Piece.item header xs

def compact (p : Profile) (xs : Bytes) := Frame.put (p.convention.encode false) [piece xs]

def compactFrame (p : Profile) (xs : Bytes) : Frame :=
  ⟨p.convention.encode false,[Chunk.make (piece xs)]⟩

def complete (p : Profile) (xs : Bytes) := Builder.emit p [piece xs]

theorem header_ok : header.Valid := by
  exact ⟨by simp [header,Kind.Valid,Flags.Valid],trivial⟩

theorem size (xs : Bytes) : (piece xs).put.length = 3+xs.length := by
  change ([2,0,0] ++ xs).length = _
  exact List.length_append

variable {xs : Bytes}

theorem writable (fit : xs.length+3 < 2^63) : Chunk.Writable (piece xs) :=
  ⟨Piece.item_valid header_ok _,by rw [size];omega⟩

theorem order (xs : Bytes) : ValidOrder ((Builder.rows [piece xs]).filterMap event) := by
  change ValidOrder [.part .whole]
  exact ⟨Parts.whole .empty,by simp [Borders,Adjacent]⟩

theorem compact_valid (p : Profile) (fit : xs.length + 3 < 2^63) :
    Structure p (compactFrame p xs) (compact p xs) := by
  have version := (p.convention.inverse false)
  have all : ∀ v ∈ [piece xs], Chunk.Writable v := by
    intro v mem;rw [List.mem_singleton.mp mem];exact writable fit
  refine ⟨Frame.parse_iff.mp (Frame.roundtrip version.2 all),?_⟩
  have mode : p.convention.footer (compactFrame p xs).flags = false := version.1
  simp only [Layout,mode]
  refine ⟨order xs,?_⟩
  have onlyData : ∀ c ∈ (compactFrame p xs).entries, c.dataOnly := by
    intro c mem
    change c ∈ [Located.mk 5 (Chunk.make (piece xs))] at mem
    rw [List.mem_singleton.mp mem]
    trivial
  exact Closing.compact onlyData

theorem compact_size (p : Profile) (xs : Bytes) :
    (compact p xs).length = xs.length + 8 + width (xs.length+3) := by
  rw [compact,Frame.put,List.length_append,List.length_cons,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,Chunk.put,blobBytes,List.length_append,size,Nat.add_comm 3 xs.length]
  change 4 + _ = _ + width _
  unfold width
  omega

def copyHead (xs : Bytes) := Varint.put (3+xs.length) ++ [2,0,0]

theorem directory (xs : Bytes) :
    Builder.dir [piece xs] = ⟨0,[⟨5,copyHead xs⟩]⟩ := by
  change Directory.mk 0 [⟨5,Varint.put (piece xs).put.length ++ [2,0,0]⟩] = _
  rw [size]
  rfl

theorem dir_size (fit : xs.length+3 < 2^63) :
    (Piece.directory (Builder.dir [piece xs])).put.length ≤ 16 := by
  have le : (copyHead xs).length ≤ 12 := by
    have h := (Varint.accepts_put (x := 3+xs.length) (by omega)).2
    simp only [copyHead,List.length_append,List.length_cons,List.length_nil]
    omega
  have small : (copyHead xs).length < 128 := by omega
  rw [directory]
  change (9 :: (Varint.put 0 ++ ((Varint.put 5 ++ blobBytes (copyHead xs)) ++ []))).length ≤ 16
  have cap : (Varint.put (copyHead xs).length).length ≤ 1 := Varint.size_iff.mpr ⟨by decide,small⟩
  rw [List.append_nil,blobBytes]
  simp only [List.length_cons,List.length_append]
  rw [show (Varint.put 0).length = 1 by decide +kernel,
      show (Varint.put 5).length = 1 by decide +kernel]
  omega

theorem dir_valid (fit : xs.length+3 < 2^63) :
    Chunk.Writable (.directory (Builder.dir [piece xs])) := by
  have wordSize := dir_size fit
  refine ⟨?_,by omega⟩
  rw [directory]
  have h := (Varint.accepts_put (x := 3+xs.length) (by omega)).2
  simp [Piece.Valid,Directory.Valid,Entry.Valid,copyHead]
  omega

theorem ready (fit : xs.length + 54 < 2^63) : Builder.Ready [piece xs] := by
  have body : xs.length + 3 < 2^63 := by omega
  have ptr : Builder.ptr [piece xs] ≤ xs.length+17 := by
    have w : width (xs.length+3) ≤ 9 := (Varint.accepts_put body).2
    have h := compact_size {} xs
    have eq := (compact_valid {} body).1.size_eq
    change Builder.ptr [piece xs] = _ at eq
    omega
  have index : (Chunk.put (.directory (Builder.dir [piece xs]))).length ≤ 17 := by
    have small := dir_size body
    rw [Chunk.put,blobBytes,List.length_append,Varint.put,ite_eq_left (by omega)]
    rw [List.length_singleton];omega
  refine ⟨?_,order xs,show 0 < 1 by decide,rfl,rfl,dir_valid body,by omega,?_⟩
  · intro v mem
    rw [List.mem_singleton.mp mem]
    exact writable body
  · let b := base (Builder.before [piece xs]) (Builder.ptr [piece xs])
    have pw : width (Builder.ptr [piece xs]) ≤ 9 := (Varint.accepts_put (by omega)).2
    have le : b ≤ xs.length+45 := by unfold b base Builder.before;omega
    have tw : width (xs.length+54) ≤ 9 := (Varint.accepts_put fit).2
    have best := least (base := b) (y := xs.length+54) (by omega)
    exact Nat.lt_of_le_of_lt best fit

theorem complete_valid (p : Profile) (fit : xs.length + 54 < 2^63) :
    Structure p (Builder.frame p [piece xs]) (complete p xs) := Builder.structured (ready fit) p

end RCompress.Container.Store
