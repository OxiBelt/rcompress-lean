import RCompress.Formats.Brotli.Rebalance
import RCompress.Cost.FactorWork

namespace RCompress.Brotli.Run.Aux
open Wire PrefixCode

/-- Two short repeat words, eight middle words including zero,
    and eight long direct words. This serves as a fixed low-work control. -/
def preset := clOrder.map (fun i =>
  if i ≥ 16 then 3 else if i = 0 ∨ 4 ≤ i ∧ i ≤ 10 then 4 else 5)

def fixed (es : List Nat) (bs : List Piece) : Option Offer := do
  let charge ← total (regular es) bs
  return ⟨0,es,2+(fields es).length+charge⟩

structure Template (es : List Nat) : Prop where
  fit : es.length ≤ 18
  range : Small es
  full : area es = 32
  closed : Closed es
  direct : ∀ i, i < 16 → (regular es i).isSome

theorem raw_valid : Template raw := by
  obtain ⟨len,bound,full,_,enabled⟩ := raw_properties
  refine ⟨Nat.le_of_eq len,bound,full,by unfold Closed;decide +kernel,?_⟩
  intro i low
  rw [beq_iff_eq.mp (List.all_eq_true.mp enabled i (List.mem_range.mpr low))];rfl

theorem preset_valid : Template preset := by
  have checked : preset.length ≤ 18 ∧ preset.all (· < 6) = true ∧ area preset = 32 ∧
      preset.getLast? ≠ some 0 ∧ (List.range 16).all (fun i => (regular preset i).isSome) = true :=
    by decide +kernel
  obtain ⟨len,bound,full,last,enabled⟩ := checked
  exact ⟨len,fun d m => of_decide_eq_true (List.all_eq_true.mp bound d m),full,last,
    fun i low => List.all_eq_true.mp enabled _ (List.mem_range.mpr low)⟩

variable {es ws : List Nat} {limit : Nat}

theorem Template.offer (valid : Template es) (ok : Input limit ws) :
    ∃ o c, fixed es (pieces 8 ws) = some o ∧ Quoted (pieces 8 ws) o c := by
  obtain ⟨_,_,t,program⟩ := plain_ok ok.bound {}
  have allowed : Offered (regular es) (plain ws) := by
    intro a m
    obtain ⟨i,hit,rfl⟩ := List.mem_map.mp m
    exact valid.direct i (Nat.lt_succ_of_le (ok.bound i hit))
  obtain ⟨ops,hit,_⟩ := (solve _ {} ws (by decide) ok.bound (starts ws)).cover _ _ allowed program
  let x := charge (regular es) ops
  have paid : total (regular es) (pieces 8 ws) = some x := by
    rw [total_bill (pieces_good 8 ws ok.bound),hit];rfl
  let o : Offer := ⟨0,es,2+(fields es).length+x⟩
  have h : Regular (pieces 8 ws) o :=
    ⟨show 0 ∈ skips by decide,valid.fit,valid.range,valid.full,x,paid,rfl⟩
  obtain ⟨c,quote⟩ := regular_quoted h valid.closed
  exact ⟨o,c,by simp [fixed,paid,o],quote⟩

theorem Template.ok (valid : Template es) (ok : Input limit ws) (scale fee : Nat) :
    ∃ x, (fixed es (pieces 8 ws)).bind (recode scale fee (pieces 8 ws)) = some x ∧
      (prefixCode limit).accepts (book ok) x.bits ∧ x.commands ≤ ws.length := by
  obtain ⟨o,c,hit,h⟩ := valid.offer ok
  obtain ⟨x,made,read,le,_⟩ := recoded scale fee ok h
  exact ⟨x,by rw [hit,Option.bind_some,made],read,le⟩

end RCompress.Brotli.Run.Aux
