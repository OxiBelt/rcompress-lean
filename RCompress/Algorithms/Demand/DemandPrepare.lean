import RCompress.Cost.DemandEnds

namespace RCompress.LZ.Demand
open Std

def last (i : Nat) : Set := TreeSet.ofList [i]

theorem last_iff {i j : Nat} : i ∈ last j ↔ i = j := by
  simp [last];exact eq_comm

def prepare (p : Limits) (cap base limit : Nat) (ts : List Token) : Option (Nat × Script) := do
  let (n,tasks) ← scan p (base+limit) base ts []
  return (n,sweep cap tasks (last n))

variable {p : Limits} {h out : Bytes} {cap k i : Nat} {ts : List Token} {s : Script}

theorem finishes (valid : Expands p h ts out) (limit : out.length ≤ k) (cap : Nat) :
    prepare p cap h.length k ts = some (h.length+out.length,
      solve cap h.length ts (last (h.length+out.length))) := by
  have hit : scan p (h.length+k) h.length ts [] =
      some (h.length+out.length,tag h.length ts) :=
    scan_iff.mpr ⟨out,valid,rfl,by omega,by simp⟩
  simp only [prepare,hit,Option.bind_eq_bind,Option.bind_some,Option.pure_def,solve]

theorem prepare_iff :
    prepare p cap h.length k ts = some (i,s) ↔
    ∃ out, Expands p h ts out ∧ out.length ≤ k ∧ i = h.length+out.length ∧
      s = solve cap h.length ts (last i) := by
  constructor
  · intro hit
    obtain ⟨⟨n,tasks⟩,got,endAt⟩ := Option.bind_eq_some_iff.mp hit
    cases endAt
    obtain ⟨data,valid,rfl,bound,rfl⟩ := scan_iff.mp got
    exact ⟨data,valid,by omega,rfl,by simp [solve]⟩
  · rintro ⟨_,valid,limit,rfl,rfl⟩
    exact finishes valid limit _

theorem compact (hit : prepare p cap h.length k ts = some (i,s)) :
    h.length ∈ s.need ∧ s.need.size ≤ min h.length p.window+1 ∧
    ts.length ≤ s.plan.length ∧ s.plan.length ≤ i-h.length ∧ i ≤ h.length+k ∧
    Least cap h.length ts (last i) s := by
  obtain ⟨data,valid,bound,rfl,rfl⟩ := prepare_iff.mp hit
  have fit : ∀ i ∈ last (h.length+data.length), i ≤ h.length+data.length :=
    fun _ mem => Nat.le_of_eq (last_iff.mp mem)
  have ok := exact valid cap fit
  obtain ⟨a,b⟩ := floor valid ok (last_iff.mpr rfl)
  exact ⟨a,ok.window valid (fun i mem => by rw [last_iff.mp mem];omega),b,
    by simpa only [Nat.add_sub_cancel_left] using ok.output valid fit,by omega,ok⟩

end RCompress.LZ.Demand
