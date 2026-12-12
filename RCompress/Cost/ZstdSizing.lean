import RCompress.Cost.ZstdPrice
import RCompress.Cost.ZstdQuotient
import RCompress.Formats.Zstd.Sizing

namespace RCompress.Zstd.Quotient
open RCompress.Zstd.Seq Wire

variable {q : Sequence} {qs : List Sequence}

theorem extra_cap (ok : Defaultable q) : extra q ≤ 60 := by
  obtain ⟨⟨lit,low,high⟩,pos,maxOffset⟩ := ok
  have log := (Nat.log2_lt (Nat.ne_of_gt pos)).mpr maxOffset
  have litWidths : litBands.all (fun b => decide (b.width ≤ 16)) = true := by decide +kernel
  have matchWidths : matchBands.all (fun b => decide (b.width ≤ 16)) = true := by decide +kernel
  obtain ⟨l,hl,_⟩ := Band.locate lit_valid (Nat.zero_le q.literals) (by omega)
  obtain ⟨m,hm,_⟩ := Band.locate match_valid low (by omega)
  have ll : l.width ≤ 16 :=
    of_decide_eq_true (List.all_eq_true.mp litWidths _ (List.mem_of_getElem? hl))
  have ml : m.width ≤ 16 :=
    of_decide_eq_true (List.all_eq_true.mp matchWidths _ (List.mem_of_getElem? hm))
  rw [extra,Band.selected_at hm,Band.selected_at hl]
  omega

theorem cost_range {y : States} (fit : y.Below defaults) (ok : Defaultable q) :
    let bits := (applySymbols (codes q) (project y)).2
    13 ≤ extra q + bits ∧ bits ≤ 17 := by
  obtain ⟨⟨x,bs⟩,edge⟩ := previous_exists ok fit
  rw [previous_cost edge]
  simp only [previous,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at edge
  obtain ⟨l,bl,left,o,bo,off,m,bm,matchCode,rfl,rfl⟩ := edge
  have len := Estimate.literal_fee ok.1.1 (Estimate.ll_bound left)
  have mat := Estimate.ml_bound matchCode
  have cap := Estimate.ml_range (codes q).ml
  have cost := of_length off
  simp only [Estimate.ML,extra,codes,List.length_append,updateBits] at cost mat cap ⊢
  by_cases active : 6 ≤ q.offset.log2 ∧ q.offset.log2 ≤ 8 <;>
    simp only [active,and_self,↓reduceIte] at cost <;> omega

theorem state_of (valid : ∀ q ∈ qs, Defaultable q) :
    ∃ y, y.Below defaults ∧ (tally qs).state = project y := by
  by_cases empty : qs = []
  · subst qs;exact ⟨zero,by unfold Triple.Below;decide,rfl⟩
  obtain ⟨⟨x,bs⟩,hit⟩ := default_chain empty valid
  exact ⟨x,(encodeChain_spec hit).start defaults_size,by rw [tally_eq hit]⟩

theorem tally_bounds (valid : ∀ q ∈ qs, Defaultable q) :
    13*(qs.length-1) ≤ (tally qs).bits ∧ (tally qs).bits ≤ 77*qs.length := by
  induction qs with
  | nil => simp [tally,blank]
  | cons q qs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp valid
    obtain ⟨y,possible,eq⟩ := state_of tail
    have := ih tail
    have range := cost_range possible head
    have upper := extra_cap head
    rw [show tally (q::qs) = prepend q (tally qs) by rfl]
    simp only [prepend,count_eq,eq,List.length_cons]
    split <;> omega

def lower (n : Nat) :=
  if n = 0 then 1 else amount n + 1 + ((17 + 13*(n-1))/8 + 1)

theorem section_lower (valid : ∀ q ∈ qs, Defaultable q) :
    lower qs.length ≤ sectionSize (tally qs) := by
  have := (tally_bounds valid).1
  rw [lower,sectionSize,count_eq]
  split <;> omega

theorem narrow (valid : ∀ q ∈ qs, Defaultable q) (small : qs.length ≤ 43690) :
    let s := tally qs
    s.state.ll < 4 ∧ s.state.ml < 3 ∧ s.count < 2^16 ∧ s.bits + 17 < 2^22 := by
  obtain ⟨y,fit,eq⟩ := state_of valid
  have := (tally_bounds valid).2
  have yf := (fits _).mpr fit
  unfold Quotient.small at yf
  simp only [count_eq,eq,project,lit,mat]
  omega

end RCompress.Zstd.Quotient
