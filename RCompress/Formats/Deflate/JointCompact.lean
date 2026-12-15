import RCompress.Formats.Deflate.JointOverlap

namespace RCompress.Deflate.JointFixed.Compact
open LZ LZ.Wave Joint

def roll (w top : Nat) (q : Calendar.Table) : Nat → Calendar.State
  | 0 => ⟨Buckets.build w [],[]⟩
  | k+1 =>
    let old := roll w top q k
    let n := top-k
    let next := (Calendar.read q n).foldl (Buckets.put w) old.live
    let emitted := (Buckets.trim w next).map (fun d => Token.copy d n)
    ⟨next,emitted ++ old.tokens⟩

theorem bank (w top : Nat) (q : Calendar.Table) (k : Nat) :
    (roll w top q k).live = (Calendar.run w top q k).live := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [roll,Calendar.run,ih]

variable {w top k : Nat} {q : Calendar.Table} {t : Token}

theorem shorter (w top : Nat) (q : Calendar.Table) (k : Nat) :
    (roll w top q k).tokens.Sublist (Calendar.run w top q k).tokens := by
  induction k with
  | zero => exact .slnil
  | succ k ih =>
    rw [roll,Calendar.run]
    simp only [bank,Calendar.emit,Buckets.trim]
    exact (List.filter_sublist.map _).append ih

theorem occurrence (fit : k ≤ top+1) {n d : Nat} (hi : n ≤ top)
    (lo : top+1 ≤ n+k)
    (present : d ∈ Buckets.trim w (Buckets.build w (Calendar.active top q (top+1-n)))) :
    Token.copy d n ∈ (roll w top q k).tokens := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [roll]
    dsimp only
    by_cases later : top+1 ≤ n+k
    · exact List.mem_append_right _ (ih (by omega) later)
    · obtain rfl := (show n = top-k by omega)
      apply List.mem_append_left
      apply List.mem_map.mpr
      rw [bank,Calendar.bank]
      rw [show top+1-(top-k) = k+1 by omega,Calendar.active,Buckets.build,List.foldl_append] at present
      exact ⟨d,present,rfl⟩

end RCompress.Deflate.JointFixed.Compact

namespace RCompress.Deflate.JointFixed.Compact
open LZ LZ.Wave Joint

def edges (r : Request) (i : Nat) :=
  let high := Sweep.top r i
  let q := Calendar.build high (Sweep.spans r i)
  Spans.literals r.work.restricted i ++ (roll r.width high q (high-2)).tokens

variable {r : Request} {i : Nat} {t : Token}

theorem subset (r : Request) (i : Nat) : (edges r i).Sublist (Sweep.edges r i) :=
  (shorter ..).append_left _

theorem allowed (hit : t ∈ edges r i) :
    r.work.restricted.Allowed i t ∧ fits r.work.cap t :=
  Sweep.usable ((subset r i).subset hit)

theorem cover (wide : 0 < r.width) (full : 2*r.width-2 ≤ r.work.cap)
    (ok : r.work.restricted.Allowed i t) (fit : fits r.work.cap t) :
    ∃ u ∈ edges r i, Replaces coding r.width r.work.cap u t := by
  cases t with
  | lit => exact ⟨_,List.mem_append_left _ (Spans.lit.mpr ok),.refl ..⟩
  | copy d n =>
    obtain ⟨s,mem,eq,low,high⟩ := Spans.matches_iff.mp ⟨ok,fit⟩
    have live : 3 ≤ n := Nat.le_trans (Nat.le_of_eq (Sweep.admitted (r := r) mem).2.2.2.1.symm) low
    have top := Nat.le_trans high (Sweep.endpoint (r := r) mem)
    have active : d ∈ Sweep.live r i n := (Sweep.ready r i n).mpr ⟨s,mem,high,eq⟩
    have good := Buckets.filled (Sweep.legal r i n) r.width
    obtain ⟨e,selected,le⟩ := Buckets.all good (List.mem_reverse.mpr active)
    have included : Token.copy e n ∈ edges r i := List.mem_append_right _
      (occurrence (by omega) top (by omega) selected)
    have first := (edge_copy.mp (allowed included).1.1).2.1
    have second := (edge_copy.mp ok.1).2.1
    have yes := (order wide (show 0 < n by omega) first second full).mpr le
    exact ⟨_,included,((Test.usable_iff ..).mp yes).replaces⟩

def selector (r : Request) (wide : 0 < r.width) (full : 2*r.width-2 ≤ r.work.cap) :
    Joint.Selector coding r.work.restricted r.width r.work.cap where
  edges := edges r
  allowed _ _ := allowed
  covers _ _ := cover wide full

theorem bound (r : Request) (i : Nat) :
    (edges r i).length ≤ 1+(Sweep.top r i-2)*(farKey r.width+1) :=
  Nat.le_trans (subset r i).length_le (Sweep.proposals ..)

end RCompress.Deflate.JointFixed.Compact
