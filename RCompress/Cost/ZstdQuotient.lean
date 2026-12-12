import RCompress.Algorithms.ZstdQuotient

namespace RCompress.Zstd.Quotient
open RCompress.Zstd.Seq

/-- Input here is in encoding order, beginning next to a known
    successor. This observes total update width, even on short paths. -/
def original (y : States) : List Sequence → Option Nat
  | [] => some 0
  | q :: qs => do
    let (x,bits) ← previous defaults (codes q) y
    return bits.length + (← original x qs)

def projected (y : Class) : List Sequence → Nat
  | [] => 0
  | q :: qs =>
    let (x,w) := applySymbols (codes q) y
    w + projected x qs

theorem observable {y : States} {qs : List Sequence} (fit : y.Below defaults)
    (valid : ∀ q ∈ qs, Defaultable q) :
    original y qs = some (projected (project y) qs) := by
  induction qs generalizing y with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨good,tail⟩ := List.forall_mem_cons.mp valid
    obtain ⟨⟨x,bs⟩,edge⟩ := previous_exists good fit
    have small := (previous_spec edge).1.fits defaults_size
    simp [original,edge,ih small tail,projected,previous_cost edge]

def classes := (List.range 12).map fun i => Class.mk (i/3) (i%3)
def representatives := classes.map fun c => Triple.mk (16*c.ll) 0 (16*c.ml)

def small (y : States) := y.ll < 64 ∧ y.ml < 64 ∧ y.off < 32
instance (y : States) : Decidable (small y) := by unfold small;infer_instance

theorem fits (y : States) : small y ↔ y.Below defaults := by
  change (_ ∧ _ ∧ _) ↔ (y.ll < 64 ∧ y.off < 32 ∧ y.ml < 64)
  exact ⟨fun h => ⟨h.1,h.2.2,h.2.1⟩,fun h => ⟨h.1,h.2.2,h.2.1⟩⟩

theorem representative_size : ∀ y ∈ representatives, y.Below defaults := by
  have good : representatives.all (fun y => decide (small y)) = true := by decide +kernel
  exact fun y hy => (fits _).mp (of_decide_eq_true (List.all_eq_true.mp good y hy))

theorem class_at {y : States} (fit : y.Below defaults) : project y ∈ classes := by
  obtain ⟨a,b,_⟩ := (fits _).mpr fit
  apply List.mem_map.mpr
  refine ⟨3*lit y.ll+mat y.ml,List.mem_range.mpr (by unfold lit mat;omega),?_⟩
  simp only [project,lit,mat,Class.mk.injEq]
  omega

/-- Each column can be probed with the other column held at
    constant width. Two requests suffice to see a hidden difference. -/
def probes : List (List Sequence) :=
  let l := Sequence.mk 1 4 3
  let m := Sequence.mk 2 4 5
  [[l],[l,l],[⟨0,4,3⟩,l],[m],[m,m]]

theorem probes_valid : ∀ qs ∈ probes, ∀ q ∈ qs, Defaultable q := by
  simp only [probes,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  unfold Defaultable sized
  decide

def signature (c : Class) := probes.map (projected c)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem separated : (representatives.map (fun y => signature (project y))).Nodup := by
  decide +kernel

theorem twelve_suffice : classes.length = 12 ∧
    ∀ y, y.Below defaults → ∃ v ∈ classes,
      ∀ qs, (∀ q ∈ qs, Defaultable q) → original y qs = some (projected v qs) := by
  exact ⟨by decide,fun _ fit => ⟨_,class_at fit,fun _ ok => observable fit ok⟩⟩

/-- No alternative summary that answers even the five probes correctly
    at every valid successor can have fewer than twelve values. -/
theorem twelve_required {α : Type} (values : List α) (run : α → List Sequence → Nat)
    (covers : ∀ y, y.Below defaults → ∃ v ∈ values,
      ∀ qs ∈ probes, original y qs = some (run v qs)) :
    12 ≤ values.length := by
  have sub : representatives.map (fun y => signature (project y)) ⊆
      values.map (fun v => probes.map (run v)) := by
    intro x mem
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp mem
    have fit := representative_size y hy
    obtain ⟨v,hv,correct⟩ := covers y fit
    refine List.mem_map.mpr ⟨v,hv,?_⟩
    apply List.map_congr_left
    intro qs h
    exact Option.some.inj ((correct qs h).symm.trans (observable fit (probes_valid qs h)))
  have le := List.Nodup.length_le_of_subset separated sub
  simpa [representatives,classes] using le

/-- One final explicit distance-one match suffices for each class. -/
def sample (c : Class) : Sequence :=
  let l := [3,1,18,15][c.ll]?.getD 0
  let m := [3,5,14][c.ml]?.getD 0
  ⟨l,4,m⟩

def realizes (c : Class) : Prop :=
  let q := sample c
  1 ≤ q.literals ∧ q.literals ≤ 18 ∧ q.offset = 4 ∧ sized q ∧ q.length ≤ 14 ∧
    (applySymbols (codes q) (project zero)).1 = c

instance (c : Class) : Decidable (realizes c) := by unfold realizes;dsimp only;infer_instance

theorem samples : classes.all (fun c => decide (realizes c)) = true := by decide +kernel

def Attained (x : States) :=
  ∃ q bs, 1 ≤ q.literals ∧ q.literals ≤ 18 ∧ q.offset = 4 ∧ q.length ≤ 14 ∧
    encodeChain defaults [q] = some (x,bs)

theorem reachable {c : Class} (ok : c ∈ classes) :
    ∃ x, x.Below defaults ∧ Attained x ∧ project x = c := by
  have yes : realizes c := of_decide_eq_true (List.all_eq_true.mp samples c ok)
  obtain ⟨lo,hi,value,cap,short,same⟩ := yes
  have good : Defaultable (sample c) := ⟨cap,by omega,by omega⟩
  obtain ⟨⟨x,bs⟩,found⟩ := previous_exists good
    (by unfold Triple.Below;decide : zero.Below defaults)
  have hit : encodeChain defaults [sample c] = some (x,extras (sample c)) := by
    simp [encodeChain,found,good.1,good.2.1]
  rw [previous_cost found] at same
  exact ⟨x,(encodeChain_spec hit).start defaults_size,⟨_,_,lo,hi,value,short,hit⟩,same⟩

theorem required_on_reachable {α : Type} (values : List α) (run : α → List Sequence → Nat)
    (covers : ∀ x, Attained x → ∃ v ∈ values,
      ∀ qs ∈ probes, original x qs = some (run v qs)) :
    12 ≤ values.length := by
  apply twelve_required values run
  intro y fit
  obtain ⟨x,bound,possible,eq⟩ := reachable (class_at fit)
  obtain ⟨v,mem,correct⟩ := covers x possible
  refine ⟨v,mem,?_⟩
  intro qs h
  have good := probes_valid qs h
  rw [observable fit good,← eq,← observable bound good,correct qs h]

end RCompress.Zstd.Quotient
