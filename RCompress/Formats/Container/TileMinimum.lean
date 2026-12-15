import RCompress.Formats.Container.TileSeparation
import RCompress.Formats.Container.EmptySeparation
import RCompress.Formats.Container.DirectoryMinimum

namespace RCompress.Container.Tiles

def Allowed (v : Piece) :=
  v = .padding 0 ∨ (∃ b, v = piece (some b)) ∨
  (∃ d, v = .directory d) ∨ ∃ f, v = .footer f

theorem transition_ok (p : Policy) (s : Brotli.Standard) (m : Machine) (idle : Gaps.Clean m)
    (v : Piece) (ok : Allowed v) (i : Nat) :
    ∃ t, Transition p s m 0 i v t 0 ∧ Gaps.Clean t := by
  have stop : Stopped m.live := by rw [idle.1];trivial
  have halt : Gaps.Clean m.halt := ⟨rfl,idle.2⟩
  rcases ok with rfl | ⟨b,rfl⟩ | ⟨d,rfl⟩ | ⟨f,rfl⟩
  · exact ⟨m,.pad,idle⟩
  · let c : Content := ⟨i,header b,[]⟩
    let t := m.collected.complete c (c.whole (flags b))
    refine ⟨⟨t,none⟩,?_,⟨rfl,rfl,idle.2.2⟩⟩
    exact .item (h := header b) (xs := []) (k := 0) (raw := (header b).put)
      (.raw stop (Nat.le_refl _)) (.whole rfl idle.2.1 trivial)
  · exact ⟨_,.directory stop,halt⟩
  · exact ⟨_,.footer stop,halt⟩

theorem execute_ok (p : Policy) (s : Brotli.Standard) (m : Machine) (idle : Gaps.Clean m)
    (base : Nat) (ps : List Piece) (ok : ∀ v ∈ ps, Allowed v) :
    ∃ t, Run p s m 0 (locate base (Builder.core ps)) t 0 ∧ Gaps.Clean t := by
  induction ps generalizing base m with
  | nil => exact ⟨m,.nil,idle⟩
  | cons v vs ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp ok
    obtain ⟨u,valid,clean⟩ := transition_ok p s m idle v first base
    obtain ⟨t,h,done⟩ := ih u clean (base+(Chunk.make v).size) rest
    exact ⟨t,.cons valid h,done⟩

theorem allowed (xs : Word) :
    ∀ v ∈ (Trailing.after (source xs)).complete (Builder.dir (source xs)), Allowed v := by
  simp only [Placement.Split.complete,Placement.Split.insert,List.forall_mem_append,
    List.forall_mem_singleton,Trailing.after,List.forall_mem_cons,source]
  have each : ∀ v ∈ xs.map piece, Allowed v := by
    intro v mem
    obtain ⟨_|b,_,rfl⟩ := List.mem_map.mp mem
    · exact .inl rfl
    · exact .inr (.inl ⟨_,rfl⟩)
  exact ⟨⟨⟨⟨.inr (.inl ⟨false,rfl⟩),each⟩,.inr (.inr (.inl ⟨_,rfl⟩))⟩,
    fun _ h => by contradiction⟩,.inr (.inr (.inr ⟨_,rfl⟩))⟩

end RCompress.Container.Tiles

namespace RCompress.Container.Tiles
open Builder

variable {xs ys : Word}

theorem feasible (p : Policy) (s : Brotli.Standard) (ok : Room (span xs)) :
    Gaps.Accept p s (initial p.profile.convention xs) (Trailing.appendix (source xs)) := by
  obtain ⟨t,run,clean⟩ := execute_ok p s {} ⟨rfl,rfl,rfl⟩ 5 _ (allowed xs)
  have done : t.Final := by
    refine ⟨by rw [clean.1];trivial,clean.2.1,?_⟩
    unfold Repeats.Consistent
    rw [clean.2.2]
    exact .inl rfl
  have layout := inspect_iff.mp (Trailing.accepted p.profile (ready ok))
  have result := extract_iff.mpr (show Represents p s 0
      (initial p.profile.convention xs ++ Trailing.appendix (source xs)) t.exported from
    ⟨_,t,0,layout,by rw [Frame.entries,offsets_eq];exact run,done,rfl⟩)
  rw [Gaps.Accept,unpack,result]
  rfl

theorem distinguishes (p : Policy) (s : Brotli.Standard) (ok : Room (span xs))
    (len : span xs = span ys) :
    Gaps.Accept p s (initial p.profile.convention xs) (Trailing.appendix (source ys)) ↔
      xs = ys := by
  constructor
  · intro h
    apply (recognizes p.profile ok len).mp
    obtain ⟨a,result⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨_,⟨_,_,_,layout,_,_,_⟩,_⟩ := unpack_iff.mp result
    exact Option.isSome_iff_exists.mpr ⟨_,inspect_iff.mpr layout⟩
  · rintro rfl;exact feasible p s ok

end RCompress.Container.Tiles

namespace RCompress.Container.Tiles

def Sufficient (p : Policy) (s : Brotli.Standard) (n cap : Nat) :=
  ∃ (save : Sized n → Nat) (restore : Nat → Bytes → Bool),
    (∀ v, save v < cap) ∧
    ∀ v tail, restore (save v) tail = Gaps.Accept p s (initial p.profile.convention v.val) tail

theorem minimum (p : Policy) (s : Brotli.Standard) {n cap : Nat} (ok : Room n) :
    Sufficient p s n cap ↔ count n ≤ cap := by
  constructor
  · rintro ⟨save,resume,bound,law⟩
    refine (codes n).minimum save ?_ _ bound
    intro a b eq
    have h : Room (span a.val) := a.property.symm ▸ ok
    have g : Room (span b.val) := b.property.symm ▸ ok
    apply Subtype.ext
    apply (distinguishes p s h (a.property.trans b.property.symm)).mp
    rw [← law,eq,law]
    exact feasible p s g
  · intro le
    refine ⟨(codes n).rank,
      fun i => Gaps.Accept p s (initial p.profile.convention ((codes n).unrank i).val),
      fun v => Nat.lt_of_lt_of_le ((codes n).bound v) le,?_⟩
    intro v tail
    simp only [Numbering.decode]

theorem universal {p : Policy} {s : Brotli.Standard} {n w : Nat}
    (fits : Gaps.BytesOnly p s (2^w)) (ok : Room n) : count n ≤ 2^w := by
  obtain ⟨save,resume,bound,law⟩ := fits
  exact (minimum p s ok).mp ⟨fun x => save (initial p.profile.convention x.val),
    resume,fun _ => bound _,fun _ => law _⟩

end RCompress.Container.Tiles
