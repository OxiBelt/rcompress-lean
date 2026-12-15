import RCompress.Algorithms.AliasTrain
import RCompress.Formats.Deflate.DonorGrouping
import RCompress.Formats.Deflate.SparseDepth

namespace RCompress.Partition

variable {A B C : Type} [DecidableEq B] [DecidableEq C]

theorem comparison (old : A → B) (next : A → C)
    (coarser : ∀ x y, old x = old y → next x = next y)
    (fee : A → Nat) (xs : List A) :
    (cache next fee xs).length ≤ (cache old fee xs).length := by
  rw [cache_eq,cache_eq]
  have contain : (leaders next fee xs).map next ⊆ (leaders old fee xs).map next := by
    intro key mem
    obtain ⟨x,here,rfl⟩ := List.mem_map.mp mem
    obtain ⟨y,hit,same,_⟩ := covers old fee ((subset next fee xs).subset here)
    exact List.mem_map.mpr ⟨y,hit,coarser _ _ same⟩
  simpa using (distinct next fee xs).length_le_of_subset contain

end RCompress.Partition

namespace RCompress.Deflate.Describe.Equivalence
open Joint Pulse.JointKey.Bucket RCompress.Deflate.Dynamic

def signature (b : Books) := sparse (batches (input b))

variable {a b : Books}

theorem coarser (left : CountsOK a) (right : CountsOK b) (same : mark a = mark b) :
    signature a = signature b := by
  rw [signature,signature,Pulse.JointKey.Bucket.equivalent,
    Pulse.JointKey.Bucket.equivalent]
  apply (meaning (total_widths left) (total_widths right)).mpr
  exact ⟨((iff_perm a b).mp same).filter _,fun w _ _ p => sound same p w⟩

theorem unused (b : Books) {w : Nat} (large : 16 ≤ w) :
    group (batches (input b)) w = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro x mem
  have h := in_range b x mem
  simp only [beq_iff_eq];omega

theorem preserves (left : CountsOK a) (right : CountsOK b)
    (same : signature a = signature b) :
    Same (batches (input a)) (batches (input b)) := by
  rw [signature,signature,Pulse.JointKey.Bucket.equivalent,
    Pulse.JointKey.Bucket.equivalent] at same
  obtain ⟨zero,other⟩ := (meaning (total_widths left) (total_widths right)).mp same
  intro p w
  by_cases none : w = 0
  · subst w;exact perm p zero
  by_cases hi : w < 16
  · exact other _ (by omega) hi p
  · rw [unused _ (Nat.le_of_not_gt hi),unused _ (Nat.le_of_not_gt hi)]

end RCompress.Deflate.Describe.Equivalence

namespace RCompress.Deflate.Describe.Equivalence
open Joint RCompress.Deflate.Dynamic

theorem stored {a : Books} (cnt : CountsOK a) (ok : Legal .complete a.literals a.distances) :
    signature a < 2^181 ∧ (Pulse.JointKey.Bucket.schedule (batches (input a))).length ≤ 140 := by
  rw [signature,Pulse.JointKey.Bucket.equivalent]
  exact ⟨Pulse.JointKey.Bucket.bits (total_widths cnt),Pulse.JointKey.Bucket.physical_reads cnt ok⟩

theorem fee {a b : Books} (left : CountsOK a) (ok : Legal .complete a.literals a.distances)
    (right : CountsOK b) (yes : Legal .complete b.literals b.distances)
    (same : signature a = signature b) :
    Joint.design a = Joint.design b ∧
      (Zeros.coder.encode a).length = (Zeros.coder.encode b).length := by
  have h := transfer left ok right yes (preserves left right same)
  simpa only [Zeros.coder,Zeros.bits_eq left,Zeros.bits_eq right] using h

end RCompress.Deflate.Describe.Equivalence

namespace RCompress.Deflate.Variant.Donor.Compact
open LZ RCompress.Deflate.Dynamic

variable {b : Books}

def idOf (base : Base b) (x : Allowed b) :=
  Describe.Equivalence.signature (revise base x.property)

theorem share (base : Base b) (x y : Allowed b) (same : idOf base x = idOf base y) :
    Group.feeAt base x = Group.feeAt base y :=
  (Describe.Equivalence.fee (valid base x.property).1 (valid base x.property).2
    (valid base y.property).1 (valid base y.property).2 same).2

def survivors (base : Base b) (ts : List Token) :=
  let bins := tally ts
  Partition.cache (idOf base) (score bins) (candidates b bins)

theorem limit (base : Base b) (ts : List Token) :
    (survivors base ts).length ≤ (Group.survivors base ts).length := by
  have same (x y : Allowed b) (eq : Group.key base x = Group.key base y) :
      idOf base x = idOf base y :=
    Describe.Equivalence.coarser (valid base x.property).1 (valid base y.property).1 eq
  have bound := Partition.comparison _ _ same (score (tally ts)) (candidates b (tally ts))
  simpa only [Partition.cache_eq,survivors,Group.survivors] using bound

theorem room (base : Base b) (ts : List Token) :
    (survivors base ts).length ≤ 569 ∧
    ∀ x : Allowed b, idOf base x < 2^181 := by
  refine ⟨Nat.le_trans (limit base ts) (Group.counted base ts).2.2,fun x => ?_⟩
  exact (Describe.Equivalence.stored (valid base x.property).1 (valid base x.property).2).1

def pick (base : Base b) (ts : List Token) :=
  let bins := tally ts
  Partition.pick (idOf base) (score bins) (Group.feeAt base)
    (candidates b bins) (inhabited base ts)

def memo (base : Base b) (ts : List Token) :=
  let bins := tally ts
  let rows := (survivors base ts).map fun x => (x,score bins x + Group.feeAt base x)
  (rows.minOn? Prod.snd).map Prod.fst

theorem selected (base : Base b) (ts : List Token) :
    memo base ts = some (pick base ts) := by
  simp only [memo,survivors,Partition.cache_eq]
  have ne := Partition.possible (idOf base) (score (tally ts)) (Group.feeAt base) (inhabited base ts)
  exact congrArg (Option.map Prod.fst) (List.minOn?_eq_some_minOn (f := Prod.snd) ne)

end RCompress.Deflate.Variant.Donor.Compact

namespace RCompress.Deflate.Variant.Donor.Compact
open LZ Wire RCompress.Deflate.Dynamic

variable {b : Books} {ts : List Token} {bs : Bits}

def result (base : Base b) (ts : List Token) :=
  let x := pick base ts
  piece base x.property ts (Describe.Zeros.coder.encode (revise base x.property))

theorem best (base : Base b) (ts : List Token) :
    permits ts (pick base ts).val ∧ ∀ x : Allowed b, permits ts x.val →
    Group.feeAt base (pick base ts) + price b ts (pick base ts).val ≤
      Group.feeAt base x + price b ts x.val := by
  obtain ⟨mem,compare⟩ := Partition.minimum (fee := score (tally ts)) (share base) (inhabited base ts)
  refine ⟨(represented (pick base ts).property).mp mem,?_⟩
  intro x ok
  have le := compare x ((represented x.property).mpr ok)
  simp only [lift_score] at le
  rw [Nat.add_comm,Nat.add_comm (Group.feeAt base x)]
  exact le

theorem cost (base : Base b) (input : Events b.ll b.dd ts bs) (pos : Nat) :
    (result base ts).span pos = (Group.result base ts).span pos := by
  let x := pick base ts
  let y := Group.pick base ts
  obtain ⟨active,compare⟩ := best base ts
  obtain ⟨old,earlier⟩ := Group.best base ts
  have tie := Nat.le_antisymm (compare y old) (earlier x active)
  have span (z : Allowed b) (ok : permits ts z.val) :
      (piece base z.property ts (Describe.Zeros.coder.encode (revise base z.property))).span pos =
        3 + baseline b ts + (Group.feeAt base z + price b ts z.val) :=
    rank base z.property input ok _ _
  exact (span x active).trans ((congrArg (fun n => 3+baseline b ts+n)
    tie).trans (span y old).symm)

end RCompress.Deflate.Variant.Donor.Compact

namespace RCompress.Deflate.Variant.Donor.Compact
open LZ Wire RCompress.Deflate.Dynamic

variable {b : Books} {ts : List Token} {bs header bodyBits : Bits} {x : Choice}

theorem valid_result (base : Base b) (input : Events b.ll b.dd ts bs) :
    Splice.Spells .complete (result base ts) ts := by
  let z := pick base ts
  have law := valid base z.property
  exact sound base z.property input (best base ts).1 (Describe.Zeros.coder.ok _ law.1 law.2)

theorem minimum (base : Base b) (input : Events b.ll b.dd ts bs) (ok : Can b x)
    (head : HeaderSpec .complete (revise base ok) header)
    (strict : BodySpec (revise base ok).ll (revise base ok).dd ts bodyBits) (pos : Nat) :
    (result base ts).span pos ≤ (Splice.Piece.dynamic (header++bodyBits)).span pos := by
  rw [cost base input]
  exact Group.minimum base input ok head strict pos

theorem wire (base : Base b) (input : Events b.ll b.dd ts bs)
    (pos : Nat) (last : Bool) :
    Live.UnitBlock .complete pos last ts ((result base ts).bits pos last) :=
  Splice.write (valid_result base input) pos last

end RCompress.Deflate.Variant.Donor.Compact
