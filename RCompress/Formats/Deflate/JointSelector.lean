import RCompress.Formats.Deflate.JointActivation

namespace RCompress.Deflate.JointFixed.Sweep
open LZ LZ.Wave Joint

def spans (r : Request) (i : Nat) :=
  Spans.allowed r.work.restricted r.work.cap i

def top (r : Request) (i : Nat) := Ring.peak Span.hi (spans r i)

def live (r : Request) (i n : Nat) :=
  Calendar.active (top r i) (Calendar.build (top r i) (spans r i)) (top r i+1-n)

def edges (r : Request) (i : Nat) :=
  Spans.literals r.work.restricted i ++ Calendar.copies r.width (top r i) (spans r i)

variable {r : Request} {i n d : Nat} {s : Span} {t : Token}

theorem endpoint (mem : s ∈ spans r i) : s.hi ≤ top r i :=
  (Ring.peak_iff.mp (Nat.le_refl (top r i))) s mem

theorem admitted (mem : s ∈ spans r i) :
    0 < s.distance ∧ s.distance ≤ r.work.cap ∧ s.distance ≤ 32768 ∧
    s.lo = 3 ∧ s.lo ≤ s.hi ∧ s.hi ≤ 258 := by
  have ⟨hit,fit⟩ := List.mem_filter.mp mem
  have lo := Ring.active hit
  have ok : r.work.restricted.Allowed i (.copy s.distance s.hi) :=
    Graph.span_iff.mp ⟨_,hit,rfl,lo,Nat.le_refl _⟩
  have valid := edge_copy.mp ok.1
  have room : s.distance ≤ r.work.cap := of_decide_eq_true fit
  have high : r.work.cap ≤ 32768 := Nat.min_le_left ..
  refine ⟨valid.2.1,room,Nat.le_trans room high,?_,lo,valid.1.2.2.2⟩
  obtain ⟨j,_,accept⟩ := List.mem_filterMap.mp hit
  rw [Graph.test] at accept
  split at accept
  next =>
    dsimp only at accept
    split at accept
    next => cases accept;rfl
    next => contradiction
  next => contradiction

theorem bounded (r : Request) (i : Nat) : top r i ≤ 258 :=
  Ring.peak_iff.mpr (fun _ hit => (admitted hit).2.2.2.2.2)

theorem ready (r : Request) (i n : Nat) :
    d ∈ live r i n ↔ ∃ s ∈ spans r i, n ≤ s.hi ∧ s.distance = d := by
  rw [live,Calendar.eligible (fun _ hit => endpoint hit) (by omega)]
  constructor
  · rintro ⟨s,mem,h,eq⟩
    have := endpoint mem
    exact ⟨s,mem,by omega,eq⟩
  · rintro ⟨s,mem,h,eq⟩
    exact ⟨s,mem,by omega,eq⟩

theorem legal (r : Request) (i n : Nat) : Buckets.Legal (live r i n) := by
  intro d hit
  obtain ⟨s,mem,_,rfl⟩ := (ready ..).mp hit
  have proof := admitted mem
  exact ⟨proof.1,proof.2.2.1⟩

end RCompress.Deflate.JointFixed.Sweep

namespace RCompress.Deflate.JointFixed.Sweep
open LZ LZ.Wave Joint

variable {r : Request} {i n d : Nat} {t : Token}

theorem usable (hit : t ∈ edges r i) :
    r.work.restricted.Allowed i t ∧ fits r.work.cap t := by
  rcases List.mem_append.mp hit with lit|copies
  · obtain ⟨b,yes,rfl⟩ := List.mem_map.mp lit
    exact ⟨Spans.lit.mp (List.mem_map.mpr ⟨_,yes,rfl⟩),rfl⟩
  obtain ⟨n,low,_,d,select,rfl⟩ := Calendar.copies_iff.mp copies
  have active := Buckets.sound (legal r i n) r.width select
  obtain ⟨s,mem,hi,rfl⟩ := (ready r i n).mp active
  exact Spans.matches_iff.mpr ⟨s,mem,rfl,by rw [(admitted mem).2.2.2.1];exact low,hi⟩

theorem cover (wide : 0 < r.width) (full : 2*r.width-2 ≤ r.work.cap)
    (ok : r.work.restricted.Allowed i t) (fit : fits r.work.cap t) :
    ∃ u ∈ edges r i, Replaces coding r.width r.work.cap u t := by
  cases t with
  | lit b => exact ⟨_,List.mem_append_left _ (Spans.lit.mpr ok),.refl ..⟩
  | copy d n =>
    obtain ⟨s,mem,eq,low,high⟩ := Spans.matches_iff.mp ⟨ok,fit⟩
    have bound := endpoint (r := r) mem
    have small : 3 ≤ n := Nat.le_trans (Nat.le_of_eq (admitted (r := r) mem).2.2.2.1.symm) low
    have active : d ∈ live r i n := (ready r i n).mpr ⟨s,mem,high,eq⟩
    obtain ⟨e,selected,le⟩ := Buckets.covers (legal r i n) r.width d active
    have included : Token.copy e n ∈ edges r i :=
      List.mem_append_right _ (Calendar.copies_iff.mpr
        ⟨n,small,Nat.le_trans high bound,e,selected,rfl⟩)
    have one := (edge_copy.mp (usable included).1.1).2.1
    have two := (edge_copy.mp ok.1).2.1
    have yes := (order wide (show 0 < n by omega) one two full).mpr le
    exact ⟨_,included,((Test.usable_iff ..).mp yes).replaces⟩

def selector (r : Request) (wide : 0 < r.width) (full : 2*r.width-2 ≤ r.work.cap) :
    Joint.Selector coding r.work.restricted r.width r.work.cap where
  edges := edges r
  allowed _ _ := usable
  covers _ _ := cover wide full

end RCompress.Deflate.JointFixed.Sweep
