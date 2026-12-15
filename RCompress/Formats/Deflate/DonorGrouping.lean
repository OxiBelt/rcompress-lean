import RCompress.Formats.Deflate.DPartsModel

namespace RCompress.Partition

variable {A B : Type} [DecidableEq B]

def add (key : A → B) (fee : A → Nat) (x : A) (ys : List A) :=
  if ys.any (fun y => decide (key y = key x ∧ fee y < fee x)) then ys
  else x::ys.filter (fun y => decide (key y ≠ key x))

def leaders (key : A → B) (fee : A → Nat) (xs : List A) := xs.foldr (add key fee) []

variable {key : A → B} {fee : A → Nat} {xs ys : List A} {x y : A}

theorem subset (key : A → B) (fee : A → Nat) (xs : List A) :
    (leaders key fee xs).Sublist xs := by
  induction xs with
  | nil => exact .slnil
  | cons z zs ih =>
    rw [leaders,List.foldr_cons,add]
    split
    · exact ih.cons _
    · exact (List.filter_sublist.trans ih).cons_cons _

theorem distinct (key : A → B) (fee : A → Nat) (xs : List A) :
    ((leaders key fee xs).map key).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons z zs ih =>
    rw [leaders,List.foldr_cons,add]
    split
    · exact ih
    · rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,ih.sublist (List.Sublist.map _ List.filter_sublist)⟩
      rintro mem
      obtain ⟨u,kept,eq⟩ := List.mem_map.mp mem
      exact (of_decide_eq_true (List.mem_filter.mp kept).2) eq

theorem introduced (key : A → B) (fee : A → Nat) (x : A) (ys : List A) :
    ∃ z ∈ add key fee x ys, key z = key x ∧ fee z ≤ fee x := by
  rw [add]
  split
  next found =>
    obtain ⟨u,hit,h⟩ := List.any_eq_true.mp found
    obtain ⟨eq,less⟩ := of_decide_eq_true h
    exact ⟨_,hit,eq,Nat.le_of_lt less⟩
  next => exact ⟨_,List.mem_cons_self,rfl,Nat.le_refl _⟩

theorem retains (key : A → B) (fee : A → Nat) (x : A) (mem : y ∈ ys) :
    ∃ z ∈ add key fee x ys, key z = key y ∧ fee z ≤ fee y := by
  rw [add]
  split
  next => exact ⟨_,mem,rfl,Nat.le_refl _⟩
  next no =>
    by_cases same : key y = key x
    · exact ⟨_,List.mem_cons_self,same.symm,Nat.le_of_not_gt (fun lt =>
        no (List.any_eq_true.mpr ⟨_,mem,decide_eq_true ⟨same,lt⟩⟩))⟩
    · exact ⟨_,List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨mem,decide_eq_true same⟩),
        rfl,Nat.le_refl _⟩

end RCompress.Partition

namespace RCompress.Partition

variable {A B : Type} [DecidableEq B] {key : A → B} {fee tax : A → Nat}
    {xs : List A} {x : A}

theorem covers (key : A → B) (fee : A → Nat) (hit : x ∈ xs) :
    ∃ y ∈ leaders key fee xs, key y = key x ∧ fee y ≤ fee x := by
  induction xs with
  | nil => contradiction
  | cons u us ih =>
    rcases List.mem_cons.mp hit with rfl|later
    · exact introduced key fee _ _
    · obtain ⟨ys,mem,eq,low⟩ := ih later
      obtain ⟨v,here,same,cheap⟩ := retains key fee u mem
      exact ⟨_,here,same.trans eq,Nat.le_trans cheap low⟩

theorem count (key : A → B) (fee : A → Nat) (xs : List A) :
    (leaders key fee xs).length ≤ xs.length :=
  (subset key fee xs).length_le

def rows (key : A → B) (fee tax : A → Nat) (xs : List A) :=
  (leaders key fee xs).map fun x => (x,fee x + tax x)

theorem possible (key : A → B) (fee tax : A → Nat) (live : xs ≠ []) :
    rows key fee tax xs ≠ [] := by
  obtain ⟨x,mem⟩ := List.exists_mem_of_ne_nil _ live
  obtain ⟨y,hit,_⟩ := covers key fee mem
  exact List.ne_nil_of_mem (List.mem_map_of_mem (f := fun x => (x,fee x + tax x)) hit)

def pick (key : A → B) (fee tax : A → Nat) (xs : List A) (live : xs ≠ []) : A :=
  ((rows key fee tax xs).minOn Prod.snd (possible key fee tax live)).1

theorem minimum (constant : ∀ x y, key x = key y → tax x = tax y) (live : xs ≠ []) :
    let best := pick key fee tax xs live
    best ∈ xs ∧ ∀ x ∈ xs, fee best + tax best ≤ fee x + tax x := by
  let a := (rows key fee tax xs).minOn Prod.snd (possible key fee tax live)
  have first : a ∈ rows key fee tax xs := List.minOn_mem ..
  obtain ⟨u,mem,eq⟩ := List.mem_map.mp first
  have same : pick key fee tax xs live = u := (congrArg Prod.fst eq).symm
  dsimp only
  rw [same]
  refine ⟨(subset key fee xs).subset mem,?_⟩
  intro x seen
  obtain ⟨y,here,group,least⟩ := covers key fee seen
  have hit : (y,fee y+tax y) ∈ rows key fee tax xs := List.mem_map.mpr ⟨_,here,rfl⟩
  have best : a.2 ≤ fee y+tax y := List.apply_minOn_le_of_mem hit
  rw [← eq,constant _ _ group] at best
  exact Nat.le_trans best (Nat.add_le_add_right least _)

end RCompress.Partition

namespace RCompress.Deflate.Variant.Donor.Group
open Wire LZ RCompress.Deflate.Dynamic

variable {b : Books}

def key (base : Base b) (x : Allowed b) :=
  Describe.Equivalence.mark (revise base x.property)

def feeAt (base : Base b) := fee base Describe.Zeros.coder

theorem constant (base : Base b) (x y : Allowed b) (same : key base x = key base y) :
    feeAt base x = feeAt base y := by
  unfold feeAt fee
  exact Describe.Equivalence.bound (valid base x.property).1 (valid base x.property).2
    (valid base y.property).1 (valid base y.property).2 same

def survivors (base : Base b) (ts : List Token) :=
  let bins := tally ts
  Partition.leaders (key base) (score bins) (candidates b bins)

def pick (base : Base b) (ts : List Token) :=
  let bins := tally ts
  Partition.pick (key base) (score bins) (feeAt base) (candidates b bins)
    (inhabited base ts)

theorem counted (base : Base b) (ts : List Token) :
    ((survivors base ts).map (key base)).Nodup ∧
      (survivors base ts).length ≤ (candidates b (tally ts)).length ∧
      (survivors base ts).length ≤ 569 := by
  have few : (survivors base ts).length ≤ (candidates b (tally ts)).length :=
    Partition.count ..
  exact ⟨Partition.distinct ..,few,Nat.le_trans few
    (Nat.le_trans (List.length_filter_le ..) (count b))⟩

theorem represents (base : Base b) (ts : List Token) (x : Allowed b) (keep : permits ts x.val) :
    ∃ y ∈ survivors base ts, key base y = key base x ∧ price b ts y.val ≤ price b ts x.val := by
  have credit := (represented (ts := ts) x.property).mpr keep
  obtain ⟨y,mem,eq,cost⟩ := Partition.covers (key base) (score (tally ts)) credit
  exact ⟨y,mem,eq,by simpa only [lift_score] using cost⟩

end RCompress.Deflate.Variant.Donor.Group

namespace RCompress.Deflate.Variant.Donor.Group
open LZ Wire RCompress.Deflate.Dynamic

variable {b : Books} {ts : List Token} {bs : Bits}

theorem best (base : Base b) (ts : List Token) :
    permits ts (pick base ts).val ∧
    ∀ x : Allowed b, permits ts x.val →
      feeAt base (pick base ts) + price b ts (pick base ts).val ≤ feeAt base x + price b ts x.val := by
  obtain ⟨kept,le⟩ := Partition.minimum (fee := score (tally ts)) (constant base) (inhabited base ts)
  refine ⟨(represented (pick base ts).property).mp kept,?_⟩
  intro x yes
  have less := le x ((represented x.property).mpr yes)
  simp only [lift_score] at less
  rw [Nat.add_comm,Nat.add_comm (feeAt base x)]
  exact less

def result (base : Base b) (ts : List Token) :=
  let winning := pick base ts
  piece base winning.property ts (Describe.Zeros.coder.encode (revise base winning.property))

theorem cost (base : Base b) (input : Events b.ll b.dd ts bs) (pos : Nat) :
    (result base ts).span pos = (precise base ts).span pos := by
  let x := winner base ts Describe.Zeros.coder
  let y := pick base ts
  obtain ⟨permitted,original⟩ := selected base ts (feeAt base)
  obtain ⟨active,grouped⟩ := best base ts
  have lt : feeAt base x + price b ts x.val ≤ feeAt base y + price b ts y.val :=
    original _ active
  have gt : feeAt base y + price b ts y.val ≤ feeAt base x + price b ts x.val :=
    grouped _ permitted
  have tag (u : Allowed b) (enabled : permits ts u.val) :
      (piece base u.property ts (Describe.Zeros.coder.encode (revise base u.property))).span pos =
        3 + baseline b ts + (feeAt base u + price b ts u.val) := by
    unfold feeAt fee
    exact rank base u.property input enabled _ _
  exact (tag y active).trans ((congrArg (fun n => 3+baseline b ts+n)
    (Nat.le_antisymm gt lt)).trans (tag x permitted).symm)

end RCompress.Deflate.Variant.Donor.Group

namespace RCompress.Deflate.Variant.Donor.Group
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
  exact Donor.optimal base input ok head strict pos

theorem wire (base : Base b) (input : Events b.ll b.dd ts bs)
    (pos : Nat) (last : Bool) :
    Live.UnitBlock .complete pos last ts ((result base ts).bits pos last) :=
  Splice.write (valid_result base input) pos last

end RCompress.Deflate.Variant.Donor.Group

namespace RCompress.Partition

variable {A B : Type} [DecidableEq B]

def cache (key : A → B) (fee : A → Nat) (xs : List A) : List A :=
  let pairs := xs.map (fun x => (x,key x))
  (leaders Prod.snd (fun z => fee z.1) pairs).map Prod.fst

theorem assigned (key : A → B) (fee : A → Nat) (xs : List A) :
    leaders Prod.snd (fun z : A × B => fee z.1) (xs.map fun x => (x,key x)) =
      (leaders key fee xs).map (fun x => (x,key x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,leaders,List.foldr_cons] at ih ⊢
    rw [ih,add,add]
    simp only [List.any_map,List.filter_map,Function.comp_def]
    split <;> rfl

theorem cache_eq (key : A → B) (fee : A → Nat) (xs : List A) :
    cache key fee xs = leaders key fee xs := by simp [cache,assigned,Function.comp_def]

end RCompress.Partition

namespace RCompress.Deflate.Variant.Donor.Group
open LZ RCompress.Deflate.Dynamic

variable {b : Books}

def memo (base : Base b) (ts : List Token) :=
  let bins := tally ts
  let rest := Partition.cache (key base) (score bins) (candidates b bins)
  let rows := rest.map fun x => (x,score bins x + feeAt base x)
  (rows.minOn? Prod.snd).map Prod.fst

theorem memo_eq (base : Base b) (ts : List Token) : memo base ts = some (pick base ts) := by
  simp only [memo,Partition.cache_eq]
  have ne := Partition.possible (key base) (score (tally ts)) (feeAt base) (inhabited base ts)
  exact congrArg (Option.map Prod.fst) (List.minOn?_eq_some_minOn (f := Prod.snd) ne)

end RCompress.Deflate.Variant.Donor.Group
