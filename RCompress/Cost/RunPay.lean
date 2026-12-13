import RCompress.Formats.Brotli.RunProgram

namespace RCompress.Brotli.Run
open Wire

abbrev Prices := Nat → Option Nat

def Known (c : Code) (p : Prices) :=
  ∀ i k, p i = some k ↔ c.Active i ∧ k = (c.word i).length

def amount (p : Prices) (i : Nat) := (p i).map (· + extraBits i)
def rates (p : Prices) (w : Nat) : Rates := ⟨amount p w,amount p (tag w)⟩
def Offered (p : Prices) (ops : List Op) := ∀ a ∈ ops, (p a.symbol).isSome = true
def charge (p : Prices) (ops : List Op) :=
  (ops.map (fun a => (amount p a.symbol).getD 0)).sum

variable {p : Prices} {c : Code} {ops : List Op} {w n v k : Nat}

theorem availability (known : Known c p) : Offered p ops ↔ Supported c ops := by
  constructor
  · intro offered a m
    obtain ⟨x,h⟩ := Option.isSome_iff_exists.mp (offered a m)
    exact ((known _ x).mp h).1
  · intro supported a m
    exact Option.isSome_iff_exists.mpr ⟨_,(known ..).mpr ⟨supported a m,rfl⟩⟩

theorem charged (known : Known c p) (offered : Offered p ops) :
    (encode c ops).length = charge p ops := by
  induction ops with
  | nil => rfl
  | cons a ops ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp offered
    obtain ⟨x,h⟩ := Option.isSome_iff_exists.mp head
    have eq := ((known _ x).mp h).2
    change (a.wire c ++ encode c ops).length = _
    rw [List.length_append,ih tail,Op.wire,List.length_append,low_length]
    simp [charge,amount,h,eq]

theorem program_price (pos : 0 < n) (ok : k ≤ budget v w n) (p : Prices) :
    charge p (program v w n k) =
      (rates p w).pay (directCount v w n k) k := by
  have count := (parts pos ok).2.2.1
  simp only [program,direct,chain,charge,List.map_append,List.sum_append,List.map_replicate,
    List.sum_replicate_nat,List.map_map,Function.comp_def,Rates.pay,rates]
  rw [List.map_const',count,List.sum_replicate_nat,Nat.mul_comm (directCount ..),Nat.mul_comm k]

theorem program_allowed (pos : 0 < n) (ok : k ≤ budget v w n) (p : Prices) :
    Offered p (program v w n k) ↔
      (rates p w).allows (directCount v w n k) k = true := by
  let l := directCount v w n k
  let ds := reps w (n-l)
  have count : ds.length = k := (parts pos ok).2.2.1
  change Offered p (direct w l ++ chain w ds) ↔ (rates p w).allows l k = true
  simp only [Offered,List.forall_mem_append,direct,chain,Rates.allows,rates,amount,
    Bool.and_eq_true,Bool.or_eq_true,Option.isSome_map,beq_iff_eq]
  constructor
  · rintro ⟨left,right⟩
    constructor
    · by_cases empty : l = 0
      · exact .inr empty
      exact .inl (left _ (List.mem_replicate.mpr ⟨empty,rfl⟩))
    by_cases empty : k = 0
    · exact .inr empty
    have nonempty : ds ≠ [] := List.length_pos_iff.mp (by omega)
    exact .inl (right _ (List.mem_map_of_mem (List.head_mem nonempty)))
  · rintro ⟨left,right⟩
    constructor
    · intro a m
      obtain ⟨ne,rfl⟩ := List.mem_replicate.mp m
      exact left.resolve_right ne
    · intro a m
      obtain ⟨x,hit,rfl⟩ := List.mem_map.mp m
      have := List.length_pos_iff.mpr (List.ne_nil_of_mem hit)
      exact right.resolve_right (by omega)

end RCompress.Brotli.Run
