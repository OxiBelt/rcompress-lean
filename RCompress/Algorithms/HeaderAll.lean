import RCompress.Algorithms.HeaderTable

namespace RCompress.Deflate.Describe.Joint

def LengthsOK (bs : List Batch) := ∀ t ∈ bs, t.value < 16

structure Candidate (bs : List Batch) (x : Choice) : Prop where
  shape : Shape x.fields
  cost : ∃ v, total (Raw x.fields) bs = some v ∧ x.price = 14 + 3*x.fields.length + v

abbrev Head := Nat × Nat × Nat

def headBits (r : Nat) (h : Head) := slot r + slot h.1 + slot h.2.1 + slot h.2.2

def heads : List Head :=
  (List.range 8).flatMap fun a =>
    (List.range 8).flatMap fun c =>
      (List.range 8).map fun z => (a,c,z)

def attach (r : Nat) (h : Head) (fee : Nat) (x : Choice) : Choice :=
  ⟨r::h.1::h.2.1::h.2.2::x.fields,26+fee+x.price⟩

def complete (bs : List Batch) (r : Nat) (t : Cells) (h : Head) : Option Choice := do
  let budget := headBits r h
  if budget ≤ 128 then
    let x ← cell t (128-budget)
    let fee ← zeros bs r h.1 h.2.1 h.2.2
    return attach r h fee x
  else none

def fixed (bs : List Batch) (r : Nat) :=
  let t := solveTable (rates bs r) symbols
  heads.filterMap (complete bs r t)

def options (bs : List Batch) := (List.range 8).flatMap (fixed bs)
def search (bs : List Batch) := (options bs).minOn? Choice.price

variable {bs : List Batch} {x : Choice} {r a c z : Nat} {h : Head}

theorem heads_iff : (a,c,z) ∈ heads ↔ a < 8 ∧ c < 8 ∧ z < 8 := by
  simp [heads]
  grind

theorem head_count : heads.length = 512 := by decide +kernel

theorem head_levels (r : Nat) (h : Head) (ds : List Nat) :
    area (r::h.1::h.2.1::h.2.2::ds) = headBits r h + area ds := by
  simp only [area_cons,headBits,Nat.add_assoc]

theorem member (ok : LengthsOK bs) (small : r < 8) (hit : x ∈ fixed bs r) : Candidate bs x := by
  obtain ⟨⟨a,c,z⟩,mem,done⟩ := List.mem_filterMap.mp hit
  obtain ⟨ra,rc,rz⟩ := heads_iff.mp mem
  rw [complete] at done
  dsimp only at done
  split at done
  next fit =>
    obtain ⟨v,found,step⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨q,price,last⟩ := Option.bind_eq_some_iff.mp step
    cases last
    obtain ⟨valid,_⟩ :=
      (solved (rates bs r) symbols _ (by omega : 128-headBits r (a,c,z) ≤ 128)).sound v found
    obtain ⟨size,bound,space,fee,cost,eq⟩ := valid
    change v.fields.length ≤ 15 at size
    constructor
    · constructor
      · simp [attach]
      · simp only [attach,List.length_cons];omega
      · simpa only [attach,Small,List.forall_mem_cons] using And.intro small
          (And.intro ra (And.intro rc (And.intro rz bound)))
      · simp only [attach,area_cons,headBits] at fit space ⊢
        omega
    · refine ⟨q+fee,?_,?_⟩
      · simp only [attach,separated bs ok,totalCost,price,cost]
        rfl
      · simp only [attach,List.length_cons];omega
  next => contradiction

theorem included (ok : LengthsOK bs) (valid : Candidate bs x) :
    ∃ y ∈ options bs, y.price ≤ x.price := by
  obtain ⟨⟨low,high,range,full⟩,v,feesEq,totalPrice⟩ := valid
  cases x with
  | mk fields price =>
    simp only at low high range full feesEq totalPrice ⊢
    obtain _ | ⟨r,_|⟨a,_|⟨c,_|⟨z,ds⟩⟩⟩⟩ := fields <;> try contradiction
    simp only [Small,List.forall_mem_cons] at range
    obtain ⟨small,ra,rc,rz,rest⟩ := range
    rw [separated bs ok,totalCost] at feesEq
    obtain ⟨firstFee,suffix,fee,pay,eq⟩ := plus_some.mp feesEq
    let h := (a,c,z)
    have occupied : headBits r h + area ds = 128 := (head_levels r h ds).symm.trans full
    have under : headBits r h ≤ 128 := by omega
    have legal : Valid (rates bs r) symbols (128-headBits r h) ⟨ds,suffix+3*ds.length⟩ := by
      refine ⟨?_,rest,?_,suffix,pay,rfl⟩
      · change ds.length ≤ 15
        simp only [List.length_cons] at high;omega
      · change area ds = _;omega
    obtain ⟨choice,hit,le⟩ :=
      (solved (rates bs r) symbols _ (by omega : 128-headBits r h ≤ 128)).cover _ legal
    refine ⟨attach r h firstFee choice,List.mem_flatMap.mpr
      ⟨r,List.mem_range.mpr small,List.mem_filterMap.mpr
        ⟨h,heads_iff.mpr ⟨ra,rc,rz⟩,?_⟩⟩,?_⟩
    · simp only [complete,under,↓reduceIte,hit,Option.bind_eq_bind,Option.bind_some]
      change (zeros bs r a c z).bind _ = _
      rw [fee];rfl
    · simp only [attach,List.length_cons] at totalPrice le ⊢
      omega

theorem optimal (ok : LengthsOK bs) (x : Choice) (valid : Candidate bs x) :
    ∃ y, search bs = some y ∧ Candidate bs y ∧ y.price ≤ x.price := by
  obtain ⟨v,mem,le⟩ := included ok valid
  have hit := List.minOn?_eq_some_minOn (f := Choice.price) (List.ne_nil_of_mem mem)
  obtain ⟨r,small,chosen⟩ := List.mem_flatMap.mp (List.minOn?_mem hit)
  exact ⟨_,hit,member ok (List.mem_range.mp small) chosen,Nat.le_trans
    (List.apply_minOn_le_of_mem mem) le⟩

end RCompress.Deflate.Describe.Joint
