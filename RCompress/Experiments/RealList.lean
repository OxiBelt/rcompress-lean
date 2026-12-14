import RCompress.Experiments.GroupInstance

namespace RCompress.Shared.Group.Real
open Wire Brotli Resize Retention Common

/-- The actual planned records move in lockstep with the inputs.
    This retains the file identity when composing groups. -/
def Realized (s : Standard) (d : Nat) (ys : List Input) (xs : List Client) :=
  ∃ rs : List Record, rs.map Record.input = ys ∧ rs.map Record.client = xs ∧
    ∀ r ∈ rs, Record.Valid s (files d) r

variable {d t : Nat} {s : Standard} {w : Window} {large : Bool}
  {xs us : List Input} {clients more : List Client}

theorem Realized.single (s : Standard) (win : w.Valid true)
    (valid : (Sharp.params w.large).allowed (One.tag (address w.bits d))) (t : Nat) :
    Realized s d [sample w d t] [client w d t] := by
  obtain ⟨r,ok,source,view⟩ := row s win valid t
  exact ⟨[r],by simp [source],by simp [view],List.forall_mem_singleton.mpr ok⟩

theorem Realized.add (left : Realized s d xs clients) (right : Realized s d us more) :
    Realized s d (xs++us) (clients++more) := by
  obtain ⟨r,a,b,c⟩ := left
  obtain ⟨v,u,w,l⟩ := right
  exact ⟨r++v,by rw [List.map_append,a,u],by rw [List.map_append,b,w],
    List.forall_mem_append.mpr ⟨c,l⟩⟩

theorem Realized.capture (real : Realized s d xs clients) (bound : d ≤ maxPrefix large) :
    ∃ b, Group.plan s large (files d).put xs = some b ∧ b.clients = clients ∧
      (∀ m, b.front m = Common.menu d clients m) := by
  obtain ⟨rs,sequence,view,valid⟩ := real
  refine ⟨⟨files d,rs⟩,plan_iff.mpr ⟨dictionary bound,sequence,valid⟩,view,?_⟩
  intro m
  simp only [Batch.front,Batch.clients,view,files,List.length_replicate]

theorem Realized.rewrite (real : Realized s d xs clients) (bound : d ≤ maxPrefix large)
    (m : Use) (lanes cut : Nat) :
    (Group.rewrite s large (files d).put xs m lanes cut).isSome ↔
      cut ∈ Common.menu d clients m := by
  obtain ⟨b,read,view,menu⟩ := real.capture bound
  rw [← menu,optimal read,Group.selected]
  simp [read]

end RCompress.Shared.Group.Real
