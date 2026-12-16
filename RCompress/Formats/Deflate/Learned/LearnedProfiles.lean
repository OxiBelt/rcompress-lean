import RCompress.Formats.Deflate.Learned.LearnedGeometry

namespace RCompress.Deflate.Learned.Skyline
open LZ Wave Wave.Joint

def request (w : Nat) := JointFixed.Request.full (history w) target 1 w 32768

theorem at_root {w d : Nat} (sat : w ≤ 16385) :
    (request w).work.restricted.Allowed (history w).length (.copy d 3) ↔ Shape w d := by
  change (Graph.indexed limits ((history w)++target).toArray 1 32768).Allowed _ _ ↔ _
  rw [Graph.full_iff (by decide) (by decide)]
  simp [Edge,LZ.before,LZ.remaining]
  change (Range limits d 3 ∧ target.length = 3 ∧ Copy (history w) d target) ↔ _
  rw [copy_iff sat]
  refine ⟨fun ok => ok.2.2,fun ok => ⟨⟨?_,by decide,by decide,by decide⟩,rfl,ok⟩⟩
  have h := ok.2
  change d ≤ 32768
  unfold anchor at h
  omega

theorem present :
    0 < PrefixCode.width Extreme.model.books.literals (lengthSymbol 3) := by decide +kernel

def rootKeys : Token → Option Nat
  | .copy d 3 => some d
  | _ => none

theorem admitted (w : Nat) {d : Nat} (sat : w ≤ 16385) (hit : d ∈ choices w) :
    (request w).work.restricted.Allowed (history w).length (.copy d 3) ∧
      Joint.fits 32768 (.copy d 3) ∧ Extreme.model.enabled (.copy d 3) := by
  have yes := (independent sat).1 d hit
  exact ⟨(at_root sat).mpr (available hit),decide_eq_true yes.2.1,decide_eq_true ⟨present,yes.2.2⟩⟩

abbrev Pick (w : Nat) :=
  Gate.Picker (Extreme.model.tariff (request w)) Extreme.model.enabled
    (request w).work.restricted w 32768

theorem unavoidable {w : Nat} (wide : 0 < w) (sat : w ≤ 16385) (sel : Pick w) :
    slots w ≤ ((sel.edges (history w).length).filterMap rootKeys).length := by
  apply least wide sat
  intro d hit
  have ⟨legal,room,on⟩ := admitted w sat hit
  obtain ⟨u,mem,better⟩ := sel.covers _ _ legal room on
  have sz := better.size
  obtain ⟨valid,fit,yes⟩ := sel.valid _ _ mem
  cases u with
  | lit a => simp [Token.size] at sz
  | copy e n =>
    change n = 3 at sz
    subst n
    have shape := (at_root sat).mp valid
    rw [Model.enabled,decide_eq_true_eq] at yes
    have live : Live Extreme.book e := ⟨shape.1,of_decide_eq_true fit,yes.2⟩
    have slow := (independent sat).1 d hit
    refine ⟨e,List.mem_filterMap.mpr ⟨_,mem,rfl⟩,shape,live,?_⟩
    exact (guarded (book := Extreme.model) (request w) wide (by decide : 0 < 3)
      (by omega : 2*w-2 ≤ 32768) live slow present).mp better

end RCompress.Deflate.Learned.Skyline
