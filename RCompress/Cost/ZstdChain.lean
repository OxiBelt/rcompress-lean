import RCompress.Cost.ZstdOptimum
import RCompress.Formats.Zstd.GroupSection

namespace RCompress.Zstd.Estimate
open RCompress.Zstd.Seq LZ Bellman Wire

def subtotal (qs : List Sequence) := (qs.map fee).sum
def consumed (qs : List Sequence) := (qs.map Sequence.literals).sum
def Direct (qs : List Sequence) := ∀ q ∈ qs, 4 ≤ q.offset

variable {qs : List Sequence} {x : States} {bs : Bits} {ts : List Token} {h xs : Bytes}

theorem direct_of_path (h : Expands Group.limits h ts xs) (l : Nat) :
    Direct (Group.groups l ts) := by
  induction h generalizing l with
  | nil => simp [Direct,Group.groups]
  | @cons _ t _ _ _ ok _ ih =>
    cases t with
    | lit b => exact ih _
    | copy d n =>
      have pos := ok.2.2.1
      rw [Group.groups,Direct,List.forall_mem_cons]
      exact ⟨show 4 ≤ d+3 by omega,ih 0⟩

theorem account (ts : List Token) (l : Nat) :
    let qs := Group.groups l ts
    consumed qs ≤ l + (Group.pool ts).length ∧
    sum price ts + 200*consumed qs = subtotal qs + 200*(Group.pool ts).length := by
  induction ts generalizing l with
  | nil => simp [Group.groups,Group.pool,consumed,sum,subtotal]
  | cons t ts ih =>
    cases t with
    | lit b =>
      have tail := ih (l+1)
      simp only [Group.groups,sum_cons,price]
      have pool : Group.pool (.lit b :: ts) = b :: Group.pool ts := by simp [Group.pool]
      rw [pool,List.length_cons]
      omega
    | copy d n =>
      have tail := ih 0
      have pool : Group.pool (.copy d n :: ts) = Group.pool ts := by simp [Group.pool]
      simp only [pool,Group.groups,sum_cons,price,offsetFee,subtotal,consumed,fee,
        List.map_cons,List.sum_cons] at tail ⊢
      omega

theorem chain_bound (ok : encodeChain defaults qs = some (x,bs)) (direct : Direct qs) :
    let bits := 8*consumed qs + 17 + bs.length
    23*bits ≤ subtotal qs + 108 ∧ subtotal qs ≤ 25*bits := by
  induction qs generalizing x bs with
  | nil => contradiction
  | cons a qs ih =>
    obtain ⟨explicit,more⟩ := List.forall_mem_cons.mp direct
    rw [encodeChain] at ok
    split at ok
    next valid =>
      split at ok
      next last =>
        subst qs
        obtain ⟨⟨_,_⟩,prev,eq⟩ := Option.bind_eq_some_iff.mp ok
        cases eq
        have price := last_bound valid.1.1 explicit prev
        simp only [rowBits,consumed,subtotal,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
          at price ⊢
        omega
      next =>
        obtain ⟨⟨y,tail⟩,suffix,part⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨⟨z,move⟩,prev,eq⟩ := Option.bind_eq_some_iff.mp part
        cases eq
        have top := local_bound valid.1.1 explicit prev
        have bottom := ih suffix more
        simp only [rowBits,consumed,subtotal,List.map_cons,List.sum_cons,List.length_append]
          at top bottom ⊢
        omega
    next => contradiction

theorem path_bound (ok : encodeChain defaults (Group.groups 0 ts) = some (x,bs))
    (valid : Expands Group.limits h ts xs) :
    let bits := 8*(Group.pool ts).length + 17 + bs.length
    23*bits ≤ sum price ts + 108 ∧ sum price ts ≤ 25*bits := by
  have chain := chain_bound ok (direct_of_path valid 0)
  have row := account ts 0
  dsimp only at chain row ⊢
  omega

theorem residue_only (ts : List Token) (none : Group.groups 0 ts = []) :
    sum price ts = 200*(Group.pool ts).length := by
  have a := account ts 0
  simpa [none,consumed,subtotal] using a.2

end RCompress.Zstd.Estimate
