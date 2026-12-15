import RCompress.Formats.Container.PlacedSpelling
import RCompress.Formats.Container.PeakCounterexample
import RCompress.Experiments.Container

namespace RCompress.Container.Placement.Joint.Spelling
open RCompress.Container.Stream.Pressure

variable {p : Profile} {s : Split} {a : Spelling}

theorem price (r : Reader) (plain : s.Plain) (ok : a.Legal s p) :
    frameBill r p (a.record s p) = Joint.price (tally r s.left) (tally r s.right)
      (r.pay a.index) (r.pay a.tail) := by
  have no := plain.2.1
  rw [List.filterMap_append,List.append_eq_nil_iff] at no
  have same : a.dir.entries =
      s.left.filterMap Located.entry ++ (a.moved s).filterMap Located.entry := by
    rw [moved,rows_shift]
    exact congrArg Directory.entries (linked plain ok).1
  have body := Joint.combine r s.left (a.moved s) (a.first s) (a.last s) (p := s.pos)
    no.1 (Split.shift_dir _ _ no.2) rfl same rfl rfl
  rw [moved,relocated] at body
  rw [frameBill,Stream.LayoutState.start,
    show (a.record s p).flags = p.convention.encode true from rfl,(p.convention.inverse true).1,
    ite_eq_left rfl,extended,entries]
  exact body

theorem footerLength (plain : s.Plain) (ok : a.Legal s p) :
    (Piece.footer s.footer).put.length ≤ a.tail.payloadSize := by
  have pos := (linked plain ok).2.1
  obtain ⟨_,raw,word,len,_⟩ := ok.2.1
  change Piece.Word (.footer a.footer) raw at word
  cases word with
  | footer good =>
    obtain ⟨x,y,h,u,rfl⟩ := good
    have one := h.1.bounds.1
    have small : (Wire.Varint.put s.pos).length ≤ y.length := by
      rw [← pos];exact Wire.Varint.shortest u.1
    have zero : (Wire.Varint.put 0).length = 1 := by
      rw [Wire.Varint.put,ite_eq_left (by decide)];rfl
    rw [← len,Piece.put,List.length_cons,List.length_cons,Footer.put,Split.footer]
    simp only [List.length_append,List.length_reverse,zero];omega

theorem directory {d : Directory} (plain : s.Plain) (ok : a.Legal s p) (hit : s.pick = some d) :
    (Piece.directory d).put.length ≤ a.index.payloadSize := by
  have span := (possible plain ok).2
  have least := (Streams.shortest s.ordered
    (Option.map_eq_some_iff.mpr ⟨_,hit,rfl⟩ :
      Streams.write s.template = some (Chunk.put (.directory d)))).2.2 _ span
  rw [ok.1.length] at least
  let k := (Chunk.put (.directory d)).length
  have eq : d = Placement.shifted s.template k := (Split.picked hit).2
  have h : payload d ≤ payload a.dir := by
    rw [eq,(linked plain ok).1]
    exact body_mono least _
  obtain ⟨_,_,word,len,_⟩ := ok.1
  rw [body_length,← len]
  exact Nat.le_trans h (piece_bound word)

end RCompress.Container.Placement.Joint.Spelling

namespace RCompress.Container.Placement.Joint.Spelling
open RCompress.Container.Stream.Pressure

def Smaller (x y : Chunk) := x.payloadSize ≤ y.payloadSize ∧
  x.lengthField.length ≤ y.lengthField.length

def Below (a b : Spelling) := Smaller a.index b.index ∧ Smaller a.tail b.tail

theorem short {v : Piece} {c : Chunk} {xs : Bytes}
    (size : v.put.length ≤ c.payloadSize) (word : c.Word xs) :
    Smaller (Chunk.make v) c :=
  ⟨size,Nat.le_trans (SelfSize.mono size) (Wire.Varint.shortest word.1.1)⟩

theorem least {a : Spelling} {p : Profile} {s : Split} {d : Directory}
    (plain : s.Plain) (ok : a.Legal s p) (hit : s.pick = some d) :
    Below (canonical s d) a :=
  ⟨short (directory plain ok hit) ok.1,short (footerLength plain ok) ok.2.1⟩

theorem payable {x y : Chunk} (r : Reader) (le : Smaller x y) (body : extra x ≤ extra y) :
    r.pay x ≤ r.pay y := by
  unfold Smaller at le
  cases r with
  | stream => exact body
  | fixed => simp only [Reader.pay,(Buffered.normal x).1,(Buffered.normal y).1];omega
  | pocket =>
    simp only [Reader.pay,Buffered.delta,Buffered.header,↓reduceIte]
    split <;> split <;> omega

theorem limits {a b : Spelling} (h : Below a b) :
    a.prefixBytes.length ≤ b.prefixBytes.length ∧ a.lastBytes.length ≤ b.lastBytes.length := by
  simp only [Below,Smaller,index,tail,prefixBytes,lastBytes,List.length_append] at *
  omega

theorem charges {a b : Spelling} (r : Reader) (h : Below a b) :
    r.pay a.index ≤ r.pay b.index ∧ r.pay a.tail ≤ r.pay b.tail := by
  refine ⟨payable r h.1 (Nat.le_refl 0),payable r h.2 ?_⟩
  exact Nat.sub_le_sub_right h.2.1 _

def measure (r : Reader) (a : Spelling) (s : Split) (p : Profile) : Trade.Cost :=
  ⟨(a.bytes s p).length,frameBill r p (a.record s p),(a.ready s p).length⟩

variable {a b : Spelling} {s : Split} {p : Profile}

theorem covers (r : Reader) (plain : s.Plain) (x : a.Legal s p)
    (y : b.Legal s p) (h : Below a b) :
    Trade.Covers (measure r a s p) (measure r b s p) := by
  obtain ⟨idx,last⟩ := charges r h
  have small := limits h
  simp only [Trade.Covers,measure,(length a s p).1,(length a s p).2,(length b s p).1,
    (length b s p).2,price r plain x,price r plain y,Joint.price]
  omega

theorem reverse (h : Below a b) (same : (a.bytes s p).length = (b.bytes s p).length) :
    Below b a := by
  rw [(length a s p).1,(length b s p).1] at same
  simp only [Below,Smaller,index,tail,prefixBytes,lastBytes,List.length_append] at *
  omega

end RCompress.Container.Placement.Joint.Spelling

namespace RCompress.Container.Placement.Joint.Spelling
open RCompress.Container.Stream.Pressure

theorem antisymm {x y : Trade.Cost} (h : Trade.Covers x y) (k : Trade.Covers y x) : x = y := by
  cases x;cases y
  simp only [Trade.Covers] at h k
  congr 1 <;> omega

/-- A single choice is simultaneously weakly best on every ledger.
    If a rival ties in size, it ties on all three coordinates. -/
theorem dominate {a : Spelling} {s : Split} {p : Profile} (plain : s.Plain) (ok : a.Legal s p) :
    ∃ d, s.pick = some d ∧ (canonical s d).Legal s p ∧ ∀ r,
      Trade.Covers (measure r (canonical s d) s p) (measure r a s p) ∧
      (((canonical s d).bytes s p).length = (a.bytes s p).length →
        measure r (canonical s d) s p = measure r a s p) := by
  have h := (Split.exists_iff s p).mpr
    ⟨(linked plain ok).2.2,_,(possible plain ok).2⟩
  obtain ⟨wire,hit⟩ := h
  obtain ⟨d,pick,_⟩ := Split.roundtrip plain hit
  have legal := standard plain (linked plain ok).2.2 pick p
  have lower := least plain ok pick
  refine ⟨d,pick,legal,?_⟩
  intro r
  have le := covers r plain legal ok lower
  exact ⟨le,fun eq => antisymm le (covers r plain ok legal (reverse lower eq))⟩

end RCompress.Container.Placement.Joint.Spelling
