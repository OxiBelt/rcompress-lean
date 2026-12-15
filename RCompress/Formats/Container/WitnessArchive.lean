import RCompress.Formats.Container.DirectoryWitness
import RCompress.Formats.Container.EmptySeparation

namespace RCompress.Container.Stream.Pressure.Fill
open Wire

theorem lists (i m : Nat) :
    let cs := locate i (rows m)
    cs.filterMap Located.entry = records i m ∧ cs.filterMap Located.directory = [] ∧
    cs.filterMap Located.footer = [] ∧ cs.filterMap Located.echo = [] ∧
    cs.filterMap event = List.replicate m (.part .whole) := by
  induction m generalizing i with
  | zero => exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | succ m ih =>
    obtain ⟨h,d,f,e,t⟩ := ih (i+4)
    have eq : rows (m+1) = unit::rows m := List.replicate_succ
    simp only [eq,locate,show unit.size = 4 from rfl,List.filterMap_cons,h,d,f,e,t,records,
      List.replicate_succ]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem copy (c : Convention) (n : Nat) :
    expected (frame c n).entries = value n := by
  obtain ⟨h,_,_,e,_⟩ := lists 5 (later n+1)
  rw [expected,located,← List.head?_filterMap,List.filterMap_append,List.filterMap_append,e,h]
  change Directory.mk 0 (records 5 (later n+1) ++ []) = _
  rw [List.append_nil];rfl

theorem lastAt (p : Profile) (c : Convention) (n : Nat) :
    Last p (frame c n).entries (pos n+(9+n)) := by
  rw [Last,Container.ending,located]
  split
  · rw [List.filter_append,List.getLast?_append];rfl
  · rw [List.getLast?_append];rfl

theorem layout (p : Profile) (n length : Nat) :
    Layout p (p.convention.encode true) (frame p.convention n).entries length := by
  obtain ⟨_,d,f,_,t⟩ := lists 5 (later n+1)
  have all : (frame p.convention n).entries.filterMap event =
      List.replicate (later n+1) (.part .whole) ++ [.other,.other] := by
    rw [located,List.filterMap_append,t];rfl
  rw [Layout,(p.convention.inverse true).1,all]
  refine ⟨(Gaps.normal _).extended,Closing.extended (ptr := pos n)
    (pos := pos n+(9+n)) (f := foot n) ?_ (.one ?_) ?_ (lastAt ..) ⟨.inl rfl,rfl⟩⟩
  · rw [List.countP_append,List.countP_replicate,ite_eq_left (by rfl)];omega
  · rw [copy,located,List.filterMap_append,d];rfl
  · rw [located,List.filterMap_append,f];rfl

theorem structured (p : Profile) {n : Nat} (lo : 8 ≤ n) (hi : n < 2^63) :
    Structure p (frame p.convention n) (wire p.convention n) :=
  ⟨file _ lo hi,layout ..⟩

end RCompress.Container.Stream.Pressure.Fill

namespace RCompress.Container.Stream.Pressure.Fill
open Wire

theorem deliver (p : Policy) (s : Brotli.Standard) (n i m : Nat) (r : Machine)
    (ok : Gaps.Clean r) :
    ∃ t, Run p s r 0 (locate i (rows m) ++
      [⟨pos n,index n⟩,⟨pos n+(9+n),last n⟩]) t 0 ∧ Gaps.Clean t ∧
      t.exported.visible = r.exported.visible ++ List.replicate m ([] : Bytes) := by
  induction m generalizing i r with
  | zero =>
    obtain ⟨u,h,e,a⟩ := Gaps.progress p s r ok (pos n) (.directory (value n))
      (.inr (.inr (.inl ⟨_,rfl⟩)))
    obtain ⟨v,g,c,b⟩ := Gaps.progress p s u e (pos n+(9+n)) (.footer (foot n))
      (.inr (.inr (.inr ⟨_,rfl⟩)))
    refine ⟨v,.cons h (.cons g .nil),c,?_⟩
    rw [b,a]
    change _ ++ [] ++ [] = _ ++ []
    simp
  | succ m ih =>
    obtain ⟨t,first,clean,seen⟩ := Gaps.progress p s r ok i (Store.piece []) (.inr (.inl rfl))
    obtain ⟨z,rest,h,eq⟩ := ih (i+4) t clean
    rw [show rows (m+1) = unit::rows m from List.replicate_succ,locate,List.cons_append]
    refine ⟨z,.cons first rest,h,?_⟩
    rw [eq,seen,List.append_assoc,List.replicate_succ]
    rfl

theorem accepted (p : Policy) (s : Brotli.Standard) {n cap : Nat}
    (lo : 8 ≤ n) (hi : n < 2^63) (budget : n ≤ cap) {parts : List Bytes}
    (same : parts.flatten = wire p.profile.convention n) :
    ∃ a, Extraction.decode p s 0 cap parts = some (a,0) ∧
      a.visible = List.replicate (later n+1) ([] : Bytes) := by
  obtain ⟨t,run,h,seen⟩ := deliver p s n 5 (later n+1) {} ⟨rfl,rfl,rfl⟩
  have done : t.Final := by
    refine ⟨by rw [h.1];trivial,h.2.1,?_⟩
    unfold Repeats.Consistent
    rw [h.2.2]
    exact .inl rfl
  refine ⟨t.exported,Extraction.accepted.mpr ⟨frame p.profile.convention n,t,
    by rw [same];exact structured _ lo hi,
    fun c mem => Nat.le_trans (admitted _ lo hi c mem) budget,?_,done,rfl⟩,seen⟩
  rw [located];exact run

theorem emptyResources (guarded : Bool) (p : Policy) (s : Brotli.Standard) {n cap : Nat}
    (lo : 8 ≤ n) (hi : n < 2^63) (budget : n ≤ cap) {parts : List Bytes}
    (same : parts.flatten = wire p.profile.convention n) :
    (Packed.decode guarded p s 0 cap parts).map (fun x => x.1.visible) =
      some (List.replicate (later n+1) ([] : Bytes)) := by
  obtain ⟨a,hit,seen⟩ := accepted p s lo hi budget same
  rw [Packed.equivalent,hit,Option.map_some]
  exact congrArg some seen

end RCompress.Container.Stream.Pressure.Fill

namespace RCompress.Container.Stream.Pressure.Fill

theorem threshold (guarded : Bool) (p : Policy) (s : Brotli.Standard) {n cap : Nat}
    (lo : 8 ≤ n) (hi : n < 2^63) {parts : List Bytes}
    (same : parts.flatten = wire p.profile.convention n) :
    (Packed.decode guarded p s 0 cap parts).isSome ↔ n ≤ cap := by
  rw [Packed.equivalent,Option.isSome_iff_exists]
  constructor
  · rintro ⟨⟨a,j⟩,hit⟩
    obtain ⟨f,_,structureOk,safe,_⟩ := Extraction.accepted.mp hit
    have eq := Frame.parse_iff.mpr structureOk.1
    rw [same,Frame.parse_iff.mpr (file _ lo hi)] at eq
    cases eq
    exact safe (index n) (by simp [frame])
  · intro fit
    obtain ⟨a,ok,_⟩ := accepted p s lo hi fit same
    exact ⟨_,ok⟩

end RCompress.Container.Stream.Pressure.Fill
