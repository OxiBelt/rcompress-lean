import RCompress.Formats.Deflate.Refit

namespace RCompress.Deflate.Describe.Refit
open RCompress.Deflate.Dynamic Wire

/-- A trial tariff may forbid any subset of repeat commands.
    The tariff itself is never transmitted. -/
def trial (mask s : Nat) :=
  if s < 16 then 6 else if mask.testBit (s-16) then 2 else 0

def probe (b : Books) (mask : Nat) : Option Proposal := do
  let q ← solve (trial mask) (Joint.input b)
  prepare .complete b (fit q.commands)

variable {b : Books} {mask : Nat} {x : Proposal}
  {p : Prices} {prev : Option Nat} {ws : List Nat} {rs : List Run}

theorem direct (mask : Nat) (prev : Option Nat) (small : ∀ w ∈ ws, w < 16) :
    ∃ rs, Plan (trial mask) prev ws rs := by
  induction ws generalizing prev with
  | nil => exact ⟨[],.empty _⟩
  | cons w ws ih =>
    obtain ⟨low,rest⟩ := List.forall_mem_cons.mp small
    let r := Run.mk w 0
    have legal : Allowed (trial mask) prev r :=
      ⟨by simp [trial,r,low],⟨show w ≤ 18 by omega,.inl (show w ≠ 16 by omega)⟩,Nat.two_pow_pos _⟩
    obtain ⟨tail,ok⟩ := ih (some (r.value prev)) rest
    have plan := Plan.step legal ok
    rw [show r.count = 1 by simp [r,Run.count,low],
      show r.value prev = w by simp [r,Run.value,low]] at plan
    exact ⟨_,plan⟩

theorem transfer (ok : Plan p prev ws rs) : Supports balancedFields rs := by
  have all : (List.range 19).all (fun i => decide (0 < Joint.Raw balancedFields i)) = true :=
    by decide +kernel
  induction ok with
  | empty => simp [Supports]
  | step enabled _ ih =>
    have small : _ < 19 := Nat.lt_succ_of_le enabled.2.1.1
    exact List.forall_mem_cons.mpr
      ⟨of_decide_eq_true (List.all_eq_true.mp all _ (List.mem_range.mpr small)),ih⟩

theorem warm (count : CountsOK b) (legal : Legal .complete b.literals b.distances)
    (ok : Plan p none (Joint.input b) rs) :
    ∃ z, prepare .complete b (fit rs) = some z ∧
      ∀ ds, Joint.Shape ds → Supports ds rs →
        z.length ≤ 14 + 3*ds.length + cost (Joint.Raw ds) rs := by
  have shape : Joint.Shape balancedFields := by
    refine ⟨by decide,by decide,?_,by decide +kernel⟩
    intro w mem
    simp [balancedFields] at mem
    omega
  obtain ⟨new,_,allow,_⟩ := minimal shape (transfer ok)
  obtain ⟨m,first,active,fields⟩ := Joint.to_meta count new
  have path : Plan (prices m) none (Joint.input b) rs := by
    rw [prices,fields];exact plan_of_support ok allow
  obtain ⟨q,done,le⟩ := (Describe.optimal _ _).cover rs path
  refine ⟨⟨m,q⟩,?_,?_⟩
  · unfold Joint.input at done
    simp [prepare,first,active,legal,quote_eq,done]
  · intro ds valid old
    obtain ⟨_,size,_,better⟩ := minimal valid old
    rw [prices,fields] at le
    simp only [Proposal.length,fields]
    unfold Joint.Raw at better ⊢
    omega

theorem total (count : CountsOK b) (legal : Legal .complete b.literals b.distances) (mask : Nat) :
    ∃ z, probe b mask = some z := by
  have range (w) (m : w ∈ Joint.input b) : w < 16 :=
    Nat.lt_succ_of_le ((List.mem_append.mp m).elim (b.left.2 _) (b.right.2 _))
  obtain ⟨rs,path⟩ := direct mask none range
  obtain ⟨q,hit,_⟩ := (Describe.optimal _ _).cover rs path
  have valid := ((Describe.optimal _ _).sound q hit).1
  obtain ⟨z,got,_⟩ := warm count legal valid
  exact ⟨z,by simp [probe,hit,got]⟩

theorem probe_valid (got : probe b mask = some x) : Valid b x := by
  obtain ⟨q,_,hit⟩ := Option.bind_eq_some_iff.mp got
  exact ⟨fit q.commands,hit⟩

/-- The extreme masks reproduce the direct-only and repeat-favoring
    command supports. Explore the six intermediate supports. -/
def masks := [1,2,3,4,5,6]

def enlarged (b : Books) := starts b ++ masks.filterMap (probe b)

theorem enlarged_valid (mem : x ∈ enlarged b) : Valid b x := by
  rcases List.mem_append.mp mem with old | new
  · exact start_valid old
  obtain ⟨_,_,hit⟩ := List.mem_filterMap.mp new
  exact probe_valid hit

end RCompress.Deflate.Describe.Refit
