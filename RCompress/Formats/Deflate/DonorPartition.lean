import RCompress.Formats.Deflate.DonorClasses
import RCompress.Formats.Deflate.DonorFlanks

namespace RCompress.Deflate.Variant.Donor.Indexed
open RCompress.Deflate.Dynamic Describe.Pulse

variable {b : Books}

def index (b : Books) := Flank.table (source b)

def label (a : Array Flank.Site) (x : Allowed b) :=
  let u := x.val
  let insert := remaining b u
  let extra := allotted b u
  (insert,extra,Flank.key a (extra::b.distances) u.symbol insert)

theorem spelling (base : Base b) (x : Allowed b) :
    Describe.Joint.input (revise base x.property) =
      (source b ++ allotted b x.val :: b.distances).set x.val.symbol (remaining b x.val) := by
  have inside : x.val.symbol < (source b).length := by rw [size base];exact x.property.1
  rw [List.set_append_left _ _ inside]
  change (source b).set _ _ ++ [_] ++ _ = _
  rw [List.append_assoc];rfl

theorem agreement (base : Base b) (x y : Allowed b)
    (same : label (index b) x = label (index b) y) :
    Flank.Agree (Describe.batches (Describe.Joint.input (revise base x.property)))
      (Describe.batches (Describe.Joint.input (revise base y.property))) := by
  simp only [label,Prod.mk.injEq] at same
  obtain ⟨insert,extra,eq⟩ := same
  rw [insert,extra] at eq
  rw [spelling,spelling,insert,extra]
  exact Flank.same eq

end RCompress.Deflate.Variant.Donor.Indexed

namespace RCompress.Deflate.Variant.Donor.Indexed
open RCompress.Deflate.Dynamic Describe Describe.Pulse

variable {b : Books}

theorem refines (base : Base b) (x y : Allowed b)
    (same : label (index b) x = label (index b) y) :
    Compact.idOf base x = Compact.idOf base y := by
  obtain ⟨zeros,positive⟩ := agreement base x y same
  have left := Joint.total_widths (valid base x.property).1
  have right := Joint.total_widths (valid base y.property).1
  unfold Compact.idOf Equivalence.signature
  rw [JointKey.Bucket.equivalent,JointKey.Bucket.equivalent,
    JointKey.Bucket.meaning left right]
  exact ⟨List.Perm.of_eq zeros,fun _ lo hi => (Pulse.all lo hi).mp (positive _)⟩

theorem constant (base : Base b) (x y : Allowed b)
    (same : label (index b) x = label (index b) y) :
    Group.feeAt base x = Group.feeAt base y :=
  Compact.share base x y (refines base x y same)

theorem allocation (base : Base b) : (index b).size = 285 := by
  rw [index,Flank.space,size base]

end RCompress.Deflate.Variant.Donor.Indexed

namespace RCompress.Partition

variable {A B C : Type} [DecidableEq B] [DecidableEq C]

theorem length_eq (old : A → B) (next : A → C) (fee : A → Nat)
    (coarser : ∀ x y, old x = old y → next x = next y) (xs : List A) :
    (cache next fee (cache old fee xs)).length = (cache next fee xs).length := by
  have seen (zs : List A) (x : A) (mem : x ∈ zs) :
      next x ∈ (leaders next fee zs).map next := by
    obtain ⟨y,here,eq,_⟩ := covers next fee mem
    exact List.mem_map.mpr ⟨y,here,eq⟩
  rw [cache_eq,cache_eq,cache_eq]
  let a := leaders old fee xs
  have le : (leaders next fee a).map next ⊆ (leaders next fee xs).map next := by
    intro c mem
    obtain ⟨v,here,rfl⟩ := List.mem_map.mp mem
    exact seen _ v ((subset old fee xs).subset ((subset next fee a).subset here))
  have ge : (leaders next fee xs).map next ⊆ (leaders next fee a).map next := by
    intro c mem
    obtain ⟨v,here,rfl⟩ := List.mem_map.mp mem
    obtain ⟨w,hit,eq,_⟩ := covers old fee ((subset next fee xs).subset here)
    rw [← coarser _ _ eq]
    exact seen a w hit
  simpa using Nat.le_antisymm ((distinct ..).length_le_of_subset le)
    ((distinct ..).length_le_of_subset ge)

end RCompress.Partition

namespace RCompress.Deflate.Variant.Donor.Indexed
open LZ RCompress.Deflate.Dynamic

variable {b : Books}

def first (b : Books) (ts : List Token) :=
  let sites := index b
  let bins := tally ts
  Partition.cache (label sites) (score bins) (candidates b bins)

def final (base : Base b) (ts : List Token) :=
  Partition.cache (Compact.idOf base) (score (tally ts)) (first b ts)

theorem count (base : Base b) (ts : List Token) :
    (final base ts).length = (Compact.survivors base ts).length :=
  Partition.length_eq _ _ _ (refines base) _

theorem classifies {ts : List Token} {x : Allowed b} (keep : permits ts x.val) :
    ∃ y ∈ first b ts, label (index b) y = label (index b) x ∧
      score (tally ts) y ≤ score (tally ts) x := by
  simp only [first,Partition.cache_eq]
  exact Partition.covers _ _ ((represented x.property).mpr keep)

theorem saved (b : Books) (ts : List Token) (work : Allowed b → Nat) :
    ((first b ts).map work).sum ≤ ((candidates b (tally ts)).map work).sum := by
  have sub : (first b ts).Sublist (candidates b (tally ts)) := by
    simp only [first,Partition.cache_eq]
    exact Partition.subset ..
  have sum {xs ys : List Nat} (h : xs.Sublist ys) : xs.sum ≤ ys.sum := by
    induction h with
    | slnil => exact Nat.le_refl _
    | cons _ _ ih => rw [List.sum_cons];omega
    | cons_cons _ _ ih => rw [List.sum_cons,List.sum_cons];omega
  exact sum (sub.map _)

theorem live (base : Base b) (ts : List Token) : first b ts ≠ [] := by
  obtain ⟨x,hit⟩ := List.exists_mem_of_ne_nil _ (inhabited base ts)
  obtain ⟨y,mem,_⟩ := classifies ((represented x.property).mp hit)
  exact List.ne_nil_of_mem mem

def chosen (base : Base b) (ts : List Token) :=
  Partition.pick (Compact.idOf base) (score (tally ts)) (Group.feeAt base)
    (first b ts) (live base ts)

def proposal (base : Base b) (ts : List Token) :=
  let bins := tally ts
  let rows := (final base ts).map fun x => (x,score bins x + Group.feeAt base x)
  (rows.minOn? Prod.snd).map Prod.fst

theorem memo (base : Base b) (ts : List Token) : proposal base ts = some (chosen base ts) := by
  simp only [proposal,final,Partition.cache_eq]
  have ne := Partition.possible (Compact.idOf base) (score (tally ts)) (Group.feeAt base) (live base ts)
  exact congrArg (Option.map Prod.fst) (List.minOn?_eq_some_minOn (f := Prod.snd) ne)

end RCompress.Deflate.Variant.Donor.Indexed

namespace RCompress.Deflate.Variant.Donor.Indexed
open LZ Wire RCompress.Deflate.Dynamic

variable {b : Books} {ts : List Token} {bs : Bits}

theorem best (base : Base b) (ts : List Token) :
    permits ts (chosen base ts).val ∧ ∀ x : Allowed b, permits ts x.val →
    Group.feeAt base (chosen base ts) + price b ts (chosen base ts).val ≤
      Group.feeAt base x + price b ts x.val := by
  let bins := tally ts
  obtain ⟨mem,compare⟩ := Partition.minimum (fee := score bins) (Compact.share base) (live base ts)
  have subset : (first b ts).Sublist (candidates b bins) := by
    simp only [first,Partition.cache_eq]
    exact Partition.subset ..
  refine ⟨(represented (chosen base ts).property).mp (subset.subset mem),?_⟩
  intro x ok
  obtain ⟨y,inFirst,eq,cheap⟩ := classifies ok
  have hold := compare y inFirst
  rw [constant base y x eq] at hold
  have le := Nat.le_trans hold (Nat.add_le_add_right cheap _)
  unfold bins at le
  simp only [lift_score] at le
  rw [Nat.add_comm,Nat.add_comm (Group.feeAt base x)]
  exact le

def result (base : Base b) (ts : List Token) :=
  let x := chosen base ts
  piece base x.property ts (Describe.Zeros.coder.encode (revise base x.property))

theorem cost (base : Base b) (input : Events b.ll b.dd ts bs) (pos : Nat) :
    (result base ts).span pos = (Compact.result base ts).span pos := by
  let x := chosen base ts
  let y := Compact.pick base ts
  obtain ⟨active,compare⟩ := best base ts
  obtain ⟨old,earlier⟩ := Compact.best base ts
  have tie := Nat.le_antisymm (compare y old) (earlier x active)
  have span (z : Allowed b) (ok : permits ts z.val) :
      (piece base z.property ts (Describe.Zeros.coder.encode (revise base z.property))).span pos =
        3 + baseline b ts + (Group.feeAt base z + price b ts z.val) :=
    rank base z.property input ok _ _
  exact (span x active).trans ((congrArg (fun n => 3+baseline b ts+n)
    tie).trans (span y old).symm)

end RCompress.Deflate.Variant.Donor.Indexed

namespace RCompress.Deflate.Variant.Donor.Indexed
open LZ Wire RCompress.Deflate.Dynamic

variable {b : Books} {ts : List Token} {bs header bodyBits : Bits} {x : Choice}

theorem valid_result (base : Base b) (input : Events b.ll b.dd ts bs) :
    Splice.Spells .complete (result base ts) ts := by
  let z := chosen base ts
  have law := valid base z.property
  exact sound base z.property input (best base ts).1 (Describe.Zeros.coder.ok _ law.1 law.2)

theorem minimum (base : Base b) (input : Events b.ll b.dd ts bs) (ok : Can b x)
    (head : HeaderSpec .complete (revise base ok) header)
    (strict : BodySpec (revise base ok).ll (revise base ok).dd ts bodyBits) (pos : Nat) :
    (result base ts).span pos ≤ (Splice.Piece.dynamic (header++bodyBits)).span pos := by
  rw [cost base input]
  exact Compact.minimum base input ok head strict pos

theorem wire (base : Base b) (input : Events b.ll b.dd ts bs)
    (pos : Nat) (last : Bool) :
    Live.UnitBlock .complete pos last ts ((result base ts).bits pos last) :=
  Splice.write (valid_result base input) pos last

end RCompress.Deflate.Variant.Donor.Indexed
