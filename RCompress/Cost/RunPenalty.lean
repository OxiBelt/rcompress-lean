import RCompress.Formats.Brotli.FactorWriter

namespace RCompress.Brotli.Run
open Wire

/-- Scale actual bits by scale+1 and add a fee per decoded command.
    The default price semantics already charges one copy of extraBits. -/
def adjust (scale fee : Nat) (p : Prices) : Prices := fun i =>
  (p i).map (fun bits => bits + scale*(bits + extraBits i) + fee)

variable {scale fee n : Nat} {p : Prices} {ops ys : List Op} {ws : List Nat}
  {r t : Repetition} {c : Code}

theorem supported_adjust : Offered (adjust scale fee p) ops ↔ Offered p ops := by
  simp [Offered,adjust]

theorem command_cap (run : Expands r ops ws t) : ops.length ≤ ws.length := by
  induction run with
  | nil => exact Nat.le_refl _
  | @cons r _ a _ _ _ _ _ ih =>
    have pos : 0 < (a.effect r).count := positive ..
    rw [List.length_cons,List.length_append,List.length_replicate]
    omega

theorem adjusted (scale fee : Nat) (allowed : Offered p ops) :
    charge (adjust scale fee p) ops = (scale+1)*charge p ops + fee*ops.length := by
  induction ops with
  | nil => simp [charge]
  | cons a ops ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp allowed
    obtain ⟨k,h⟩ := Option.isSome_iff_exists.mp head
    change (amount (adjust scale fee p) a.symbol).getD 0 + charge _ ops =
      (scale+1)*((amount p a.symbol).getD 0 + charge p ops)+fee*(a::ops).length
    rw [ih tail,Nat.mul_add,List.length_cons,Nat.mul_succ]
    simp only [amount,adjust,h,Option.map_some,Option.getD_some,Nat.succ_mul]
    omega

theorem weighted (scale fee : Nat) (fit : ∀ i ∈ ws, i ≤ 15) (known : Known c p)
    (on : Supported c ops) (run : Expands {} ops ws t) :
    ∃ out u, spell (adjust scale fee p) (pieces 8 ws) = some out ∧ Supported c out ∧
      Expands {} out ws u ∧ (scale+1)*(encode c out).length + fee*out.length ≤
        (scale+1)*(encode c ops).length + fee*ops.length := by
  have allowed := (availability known).mpr on
  have best := solve (adjust scale fee p) {} ws (by decide) fit (Aux.starts ws)
  obtain ⟨out,hit,cheap⟩ := best.cover ops t (supported_adjust.mpr allowed) run
  obtain ⟨provided,u,done⟩ := best.sound _ hit
  have actual := supported_adjust.mp provided
  rw [adjusted _ _ actual,adjusted _ _ allowed] at cheap
  exact ⟨_,_,hit,(availability known).mp actual,done,by rwa [charged known actual,charged known allowed]⟩

theorem lex_cost {a b u v : Nat} (limit : v ≤ n)
    (weak : (n+1)*a + u ≤ (n+1)*b + v) : a < b ∨ (a = b ∧ u ≤ v) := by
  by_cases lt : a < b
  · exact .inl lt
  by_cases eq : a = b
  · right;subst b;exact ⟨rfl,by omega⟩
  have more := Nat.mul_le_mul_left (n+1) (show b+1 ≤ a by omega)
  rw [Nat.mul_succ] at more;omega

theorem lex (fit : ∀ i ∈ ws, i ≤ 15) (known : Known c p) (on : Supported c ops)
    (run : Expands {} ops ws t) :
    ∃ out u, spell (adjust ws.length 1 p) (pieces 8 ws) = some out ∧ Supported c out ∧
      Expands {} out ws u ∧ ((encode c out).length < (encode c ops).length ∨
        ((encode c out).length = (encode c ops).length ∧ out.length ≤ ops.length)) := by
  obtain ⟨out,u,hit,offered,done,le⟩ := weighted ws.length 1 fit known on run
  rw [Nat.one_mul,Nat.one_mul] at le
  exact ⟨out,u,hit,offered,done,lex_cost (command_cap run) le⟩

end RCompress.Brotli.Run
