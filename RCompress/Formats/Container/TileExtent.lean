import RCompress.Formats.Container.TileFusion

namespace RCompress.Container.Trailing
open Builder Placement

def close (qs : List Piece) : List Piece := [.directory (dir qs),.footer (after qs).footer]

def cross (p : Profile) (ps qs : List Piece) : Frame :=
  ⟨p.convention.encode true,core (ps++close qs)⟩

variable {ps qs : List Piece}

theorem crossed (p : Profile) (left : Ready ps) (right : Ready qs) :
    Frame.parse (Frame.put (p.convention.encode true) ps ++ appendix qs) =
      some (cross p ps qs) := by
  have join : Frame.put (p.convention.encode true) ps ++ appendix qs =
      Frame.put (p.convention.encode true) (ps ++ close qs) := by
    simp [Frame.put,appendix,close,List.flatMap_append]
  rw [join]
  apply Frame.roundtrip (p.convention.inverse true).2
  have footer : (after qs).footer.Valid :=
    ⟨by change 0 < 2^63;decide,(Split.allowed_iff.mp right.ok).1⟩
  have bound := (Footer.written footer).valid.2.2
  have last : Chunk.Writable (.footer (after qs).footer) :=
    ⟨footer,by rw [Piece.put,List.length_cons];omega⟩
  have first : ∀ x ∈ ps, Chunk.Writable x := (List.forall_mem_append.mp left.plain.1).1
  simp only [List.forall_mem_append,close,List.forall_mem_cons]
  exact ⟨first,right.writable,last,by simp⟩

theorem rows_cross (p : Profile) (ps qs : List Piece) :
    (cross p ps qs).entries = rows ps ++ locate (ptr ps) (core (close qs)) := by
  rw [Frame.entries,cross]
  simp only [core,List.map_append,rows,offsets_eq,locate_append,ptr]

theorem signals (p : Profile) (left : Ready ps) (qs : List Piece) :
    (cross p ps qs).entries.filterMap Located.directory = [(ptr ps,dir qs)] ∧
    ∃ k, (cross p ps qs).entries.filterMap Located.footer = [(k,(after qs).footer)] := by
  have d : (rows ps).filterMap Located.directory = [] := by
    have h := left.plain.2.1
    rw [List.filterMap_append,List.append_eq_nil_iff] at h
    exact h.1
  have f : (rows ps).filterMap Located.footer = [] := by
    have h := left.plain.2.2
    rw [List.filterMap_append,List.append_eq_nil_iff] at h
    exact h.1
  rw [rows_cross,List.filterMap_append,List.filterMap_append,d,f]
  exact ⟨rfl,_,rfl⟩

end RCompress.Container.Trailing

namespace RCompress.Container.Trailing
open Builder Placement

variable {ps qs : List Piece}

theorem aligned (p : Profile) (left : Ready ps) (right : Ready qs)
    (ok : (inspect p (Frame.put (p.convention.encode true) ps ++ appendix qs)).isSome) :
    ptr ps = ptr qs := by
  obtain ⟨f,hit⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨wire,_,closed⟩ := inspect_iff.mp hit
  have same := Option.some.inj ((Frame.parse_iff.mpr wire).symm.trans (crossed p left right))
  subst f
  obtain ⟨only,k,last⟩ := signals p left qs
  have mode : p.convention.footer (cross p ps qs).flags = true :=
    (p.convention.inverse true).1
  rw [mode] at closed
  cases closed with
  | extended _ directory ending _ check =>
    rw [last,List.cons.injEq,Prod.mk.injEq] at ending
    cases directory with
    | none eq => rw [only] at eq;contradiction
    | one eq =>
      rw [only,List.cons.injEq,Prod.mk.injEq] at eq
      rw [eq.1.1,← check.2,← ending.1.2]
      rfl

end RCompress.Container.Trailing

namespace RCompress.Container.Tiles

theorem universal_tail (p : Policy) (s : Brotli.Standard) {xs ys : Word}
    (left : Room (span xs)) (right : Room (span ys)) :
    Gaps.Accept p s (initial p.profile.convention xs) (Trailing.appendix (source ys)) ↔ xs = ys := by
  constructor
  · intro yes
    obtain ⟨out,hit⟩ := Option.isSome_iff_exists.mp yes
    obtain ⟨a,⟨frame,_,_,valid,_⟩,_⟩ := unpack_iff.mp hit
    have eq := Trailing.aligned p.profile (ready left) (ready right)
      (Option.isSome_iff_exists.mpr ⟨frame,inspect_iff.mpr valid⟩)
    rw [cursor,cursor] at eq
    exact (distinguishes p s left (Nat.add_left_cancel eq)).mp yes
  · rintro rfl;exact feasible p s left

end RCompress.Container.Tiles
