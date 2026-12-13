import RCompress.Spec.HeaderCost

namespace RCompress.Deflate.Describe.Joint
open RCompress.Deflate.Dynamic PrefixCode

def symbols : List Nat := [8,7,9,6,10,5,11,4,12,3,13,2,14,1,15]

def model (r w d : Nat) (s : Nat) := if s = 16 then r else if s = w then d else 0

def repeated (r a c z : Nat) : Prices := fun s =>
  if s = 16 then r else if s = 17 then a else if s = 18 then c else if s = 0 then z else 0

def rates (bs : List Batch) (r : Nat) : Tariff := fun w d =>
  total (model r w d) (group bs w)

def zeros (bs : List Batch) (r a c z : Nat) := total (repeated r a c z) (group bs 0)

/-- Missing trailing fields behave like zeros. -/
def fees (R : Tariff) : List Nat → List Nat → Amount
  | [],_ => some 0
  | w::ws,ds => plus (R w (ds.headD 0)) (fees R ws ds.tail)

def Raw (fields : List Nat) : Prices := width (scatter fields)

variable {p p' : Prices} {ws ds : List Nat} {r w : Nat}

theorem same_total (h : Same p p' w) (bs : List Batch) :
    total p (group bs w) = total p' (group bs w) := by
  have all (rows : List Batch) (ok : ∀ b ∈ rows, b.value = w) :
      total p rows = total p' rows := by
    induction rows with
    | nil => rfl
    | cons b rows ih =>
      obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
      have same : Same p p' b.value := head ▸ h
      rw [total_cons,total_cons,same.rate_eq,ih tail]
  exact all _ (fun _ mem => beq_iff_eq.mp (List.mem_filter.mp mem).2)

theorem priced (bs : List Batch) (shared : p 16 = r)
    (distinct : ws.Nodup) (range : ∀ u ∈ ws, 0 < u ∧ u < 16)
    (chosen : ∀ i w, ws[i]? = some w → p w = width ds i) :
    subset p ws bs = fees (rates bs r) ws ds := by
  induction ws generalizing ds with
  | nil =>
    have eq : bs.filter (fun b => ([] : List Nat).contains b.value) = [] := by
      apply List.filter_eq_nil_iff.mpr;intros;simp
    rw [subset,eq,total_nil,fees]
  | cons y ys ih =>
    obtain ⟨notIn,rest⟩ := List.nodup_cons.mp distinct
    obtain ⟨low,high⟩ := List.forall_mem_cons.mp range
    have eq : p y = ds.headD 0 := by
      have := chosen 0 y rfl
      cases ds <;> exact this
    have same : Same p (model r y (ds.headD 0)) y :=
      ⟨by simp [model,show y ≠ 16 by omega,eq],by simp [model,shared],
        by intro;omega,by intro;omega⟩
    rw [partition p bs notIn,fees,same_total same,ih rest high]
    · rfl
    · intro i w mem
      simpa [width] using chosen (i+1) w (by simpa)

theorem price_of {fields : List Nat} {s : Nat} (low : s < 19) :
    Raw fields s = width fields (permutation.idxOf s) := by
  simp only [Raw,scatter,width,List.getElem?_map,List.getElem?_range low];rfl

theorem lookup_index {i w : Nat} (mem : symbols[i]? = some w) :
    w < 16 ∧ permutation.idxOf w = 4+i := by
  have check : (List.range symbols.length).all (fun j =>
      let v := symbols[j]?.getD 0
      decide (v < 16 ∧ permutation.idxOf v = 4+j)) = true := by decide +kernel
  have hit := List.all_eq_true.mp check i
    (List.mem_range.mpr (List.getElem?_eq_some_iff.mp mem).choose)
  simpa [mem] using hit

theorem partition_symbols :
    (0::symbols).Nodup ∧ (∀ v ∈ symbols, 0 < v ∧ v < 16) ∧
    (List.range 16).all (fun v => (0::symbols).contains v) = true := by
  refine ⟨by decide +kernel,?_,by decide +kernel⟩
  have check : symbols.all (fun v => decide (0 < v ∧ v < 16)) = true := by decide +kernel
  exact fun v h => of_decide_eq_true (List.all_eq_true.mp check v h)

theorem price_tail (r a c z : Nat) (ds : List Nat) (i w : Nat) (mem : symbols[i]? = some w) :
    Raw (r::a::c::z::ds) w = width ds i := by
  obtain ⟨low,idx⟩ := lookup_index mem
  rw [price_of (by omega : w < 19),idx,Nat.add_comm]
  simp [width]

def totalCost (bs : List Batch) (r a c z : Nat) (ds : List Nat) :=
  plus (zeros bs r a c z) (fees (rates bs r) symbols ds)

theorem separated (bs : List Batch) (valid : ∀ t ∈ bs, t.value < 16)
    (r a c z : Nat) (ds : List Nat) :
    total (Raw (r::a::c::z::ds)) bs = totalCost bs r a c z ds := by
  let p := Raw (r::a::c::z::ds)
  have full : subset p (0::symbols) bs = total p bs := by
    apply congrArg (total p)
    exact List.filter_eq_self.mpr (fun v hv =>
      List.all_eq_true.mp partition_symbols.2.2 v.value (List.mem_range.mpr (valid v hv)))
  have same : Same p (repeated r a c z) 0 := by
    constructor <;> intros <;> unfold p <;> rw [price_of (by decide)] <;> rfl
  have tags := List.nodup_cons.mp partition_symbols.1
  change total p bs = _
  rw [← full,partition _ _ tags.1,same_total same,
    priced bs (r := r) (by rw [price_of (by decide)];rfl)
      tags.2 partition_symbols.2.1 (price_tail r a c z ds)]
  rfl

theorem batch_values (bounded : ∀ w ∈ ws, w < 16) : ∀ t ∈ batches ws, t.value < 16 := by
  intro t mem
  have word : t.value ∈ (batches ws).flatMap Batch.expand :=
    List.mem_flatMap.mpr ⟨t,mem,List.mem_replicate.mpr ⟨Nat.ne_of_gt (Nat.zero_lt_succ _),rfl⟩⟩
  rw [decode_batches] at word
  exact bounded _ word

end RCompress.Deflate.Describe.Joint
