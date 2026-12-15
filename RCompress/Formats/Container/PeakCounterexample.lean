import RCompress.Formats.Container.PeakPlacement
import RCompress.Formats.Container.ArchiveProfile
import RCompress.Formats.Container.EmptySeparation

namespace RCompress.Container.Placement.Joint.Examples
open Trade

def triple := List.replicate 3 (Store.piece [])

theorem source : Trade.Source triple := by
  refine ⟨?_,?_,?_⟩
  · intro x h
    rw [List.eq_of_mem_replicate h];exact Store.writable (by decide)
  · decide +kernel
  · decide +kernel

theorem cuts : ∀ i : Fin 4, let t := (Batch.gap triple i).template
    Activation.frame (staticPart t) = 21 ∧
    Placement.valid (Placement.shifted t 21) ∧ span (Placement.shifted t 21) = 21 ∧
    evaluate (basis triple) (describe (Batch.gap triple i)) i 21 =
      some (record triple i 21) := by
  decide +kernel

end RCompress.Container.Placement.Joint.Examples

namespace RCompress.Container.Placement.Joint.Examples
open Trade

theorem spanAt (i : Fin 4) : solve (Batch.gap triple i).template = 21 := by
  let t := (Batch.gap triple i).template
  obtain ⟨base,valid,price,_⟩ := cuts i
  have lo := (Activation.range Activation.frame_mono (staticPart t) (events t)).1
  have hi := Placement.no_smaller (t := t) (y := 21) ((Placement.valid_iff.mp valid).1)
    (by rw [target,span_eq];exact Nat.le_of_eq price)
  exact Nat.le_antisymm hi (base ▸ lo)

theorem slot (i : Nat) (ok : i < 4) :
    (candidates triple)[i]? = some (some (record triple i 21)) := by
  have le : i ≤ triple.length := by change i ≤ 3;omega
  have fixed := spanAt ⟨i,ok⟩
  have h := Trade.complete {} (Batch.gap triple i) (source.every i) 21 (fun _ => fixed.symm)
  rw [Batch.joined,Batch.back le] at h
  rw [Trade.measured_at {} source le,← h]
  exact congrArg some (cuts ⟨i,ok⟩).2.2.2

def priced := [record triple 0 21,record triple 1 21,record triple 2 21,record triple 3 21]

theorem rows : Trade.live triple = priced := by
  have all : candidates triple = priced.map some := by
    apply List.ext_getElem?
    intro i
    by_cases h : i < 4
    · rw [slot i h]
      have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases cases with rfl|rfl|rfl|rfl <;> rfl
    · rw [List.getElem?_eq_none (by rw [slots];exact Nat.le_of_not_gt h),
        List.getElem?_eq_none (by exact Nat.le_of_not_gt h)]
  rw [Trade.live,all]
  rfl

end RCompress.Container.Placement.Joint.Examples

namespace RCompress.Container.Placement.Joint.Examples
open Trade

def view (xs : List Site) :=
  xs.map fun a => (a.query,a.cost.bytes,a.cost.queue,a.cost.available)

def full := Trade.efficient (oracle triple)
def restricted := Trade.efficient ((Trade.plan triple).map (reprice triple))

theorem prices :
    view (Trade.live triple) = [(0,42,12,38),(1,42,8,34),(2,42,8,30),(3,42,12,26)] ∧
    view full = [(1,42,8,34),(2,42,10,30),(3,42,14,26)] ∧
    view restricted = [(2,42,10,30),(3,42,14,26)] := by
  rw [full,restricted,Trade.plan,oracle,rows]
  decide +kernel

end RCompress.Container.Placement.Joint.Examples

namespace RCompress.Container.Placement.Joint.Examples
open Trade

theorem simple (i : Nat) (d : Directory) :
    let ps := (Batch.gap triple i).complete d
    (∀ v ∈ ps, Gaps.Simple v) ∧ ps.countP Gaps.present = 3 := by
  let s := Batch.gap triple i
  have items : ∀ v ∈ s.front++s.back, Gaps.Simple v := by
    change ∀ v ∈ (Batch.gap triple i).front ++ (Batch.gap triple i).back, _
    rw [Batch.joined]
    exact fun v h => .inr (.inl (List.eq_of_mem_replicate h))
  have counts : s.front.countP Gaps.present+s.back.countP Gaps.present = 3 := by
    rw [← List.countP_append]
    change ((Batch.gap triple i).front ++ (Batch.gap triple i).back).countP _ = _
    rw [Batch.joined];decide
  have both := List.forall_mem_append.mp items
  change (∀ v ∈ s.complete d, Gaps.Simple v) ∧ (s.complete d).countP Gaps.present = 3
  simp only [Split.complete,Split.insert,List.forall_mem_append,List.forall_mem_singleton,
    List.countP_append,show [Piece.directory d].countP Gaps.present = 0 from rfl,
    show [Piece.footer s.footer].countP Gaps.present = 0 from rfl,Nat.add_zero]
  exact ⟨⟨⟨⟨both.1,.inr (.inr (.inl ⟨_,rfl⟩))⟩,both.2⟩,
    .inr (.inr (.inr ⟨_,rfl⟩))⟩,counts⟩

theorem resources (p : Policy) (s : Brotli.Standard) {a : Site} (live : a ∈ Trade.live triple) :
    unpack p s 0 (render triple p.profile a) = some [[],[],[]] := by
  have ok : Trade.Materialized p.profile triple a := (present p.profile source).mp live
  obtain ⟨_,_,_,structural,_⟩ := selected source ok
  let g := Batch.gap triple a.query
  let d := Placement.shifted g.template a.span
  let ps := g.complete d
  have ⟨all,n⟩ := simple a.query d
  obtain ⟨t,run,clean,see⟩ := Gaps.visible p s {} ⟨rfl,rfl,rfl⟩ 5 ps all
  have done : t.Final := by
    refine ⟨by rw [clean.1];trivial,clean.2.1,?_⟩
    unfold Repeats.Consistent
    rw [clean.2.2]
    exact .inl rfl
  have eq : ps.countP Gaps.present = 3 := n
  rw [eq] at see
  refine unpack_iff.mpr ⟨_,⟨_,t,0,inspect_iff.mp structural,?_,done,rfl⟩,see⟩
  rw [Frame.entries,offsets_eq];exact run

end RCompress.Container.Placement.Joint.Examples
