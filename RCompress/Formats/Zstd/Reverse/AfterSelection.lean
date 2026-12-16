import RCompress.Formats.Zstd.Reverse.EarlyParity

namespace RCompress.Zstd.Backward.Post
open LZ Wave Wave.Joint RCompress.Zstd.Joined

def Scheduled (r : Joined.Request) (ts : List Token) (n : Nat) :=
  ∃ ops, Rebase.Program r.work.cap ts ops ∧
  ∃ tasks, Schedule [Direct.mode r.width] ops tasks ∧ tasks.length = n

def Selected (r : Joined.Request) (ts : List Token) :=
  Expands Group.limits [] ts r.source ∧ ∃ n, Scheduled r ts n ∧
    Project.Minimal (Stored.Physical r) ((Stored.body ts).length,n)

def paths (r : Joined.Request) :=
  (LZ.enumerate Group.limits [] r.source).filter fun ts => Rebase.required ts ≤ r.work.cap

def cost (r : Joined.Request) (ts : List Token) := Direct.Period.cost r.width r.work.cap ts

def fee (r : Joined.Request) (ts : List Token) : Price := (Stored.measured ts,cost r ts)

def keep (r : Joined.Request) :=
  let all := paths r
  let front := Joint.Oracle.pareto (all.map (fee r))
  all.filter fun ts => fee r ts ∈ front

variable {r : Joined.Request} {ts : List Token} {n : Nat} {p : Price}

theorem membership : ts ∈ paths r ↔
    Expands Group.limits [] ts r.source ∧ Rebase.required ts ≤ r.work.cap := by
  simp [paths,LZ.mem_enumerate]

theorem minimum (wide : 0 < r.width) (ok : ts ∈ paths r) :
    Scheduled r ts (cost r ts) := by
  have ⟨live,room⟩ := membership.mp ok
  have prog := Rebase.maximal live room
  have ⟨sched,len,_⟩ := Direct.optimal (Direct.live (prog.read live) wide)
  exact ⟨_,prog,_,sched,len.trans (Direct.Period.result live wide _).symm⟩

theorem lower (wide : 0 < r.width) (legal : Expands Group.limits [] ts r.source)
    (ok : Scheduled r ts n) : ts ∈ paths r ∧ cost r ts ≤ n := by
  obtain ⟨_,prog,_,sched,rfl⟩ := ok
  rw [cost,Direct.Period.result legal wide]
  exact ⟨membership.mpr ⟨legal,prog.required_le⟩,Direct.lower (prog.keeps sched)⟩

theorem frontier (wide : 0 < r.width) (small : r.source.length ≤ 131072) :
    p ∈ Joint.Oracle.pareto ((paths r).map (fee r)) ↔ Project.Minimal (Stored.Physical r) p := by
  rw [Joint.Oracle.undominated]
  change Project.Minimal (fun q => q ∈ (paths r).map (fee r)) p ↔ _
  symm
  apply Floor.same
  · intro q hit
    obtain ⟨xs,h,rfl⟩ := List.mem_map.mp hit
    have legal := (membership.mp h).1
    exact ⟨_,legal,(Stored.stored legal small).symm,minimum wide h⟩
  · rintro q ⟨xs,h,len,run⟩
    have ⟨seen,lo⟩ := lower wide h run
    exact ⟨_,List.mem_map.mpr ⟨_,seen,rfl⟩,Nat.le_of_eq ((Stored.stored h small).trans len),lo⟩

theorem retained (wide : 0 < r.width) (small : r.source.length ≤ 131072) :
    ts ∈ keep r ↔ Selected r ts := by
  simp only [keep,List.mem_filter,decide_eq_true_eq,frontier wide small]
  constructor
  · rintro ⟨seen,best⟩
    have legal := (membership.mp seen).1
    rw [fee,Stored.stored legal small] at best
    exact ⟨legal,_,minimum wide seen,best⟩
  · rintro ⟨legal,k,plan,best⟩
    have ⟨seen,lo⟩ := lower wide legal plan
    have real : Stored.Physical r (fee r ts) :=
      ⟨_,legal,(Stored.stored legal small).symm,minimum wide seen⟩
    have eq := best.2 _ real ⟨Nat.le_of_eq (Stored.stored legal small),lo⟩
    exact ⟨seen,eq.symm ▸ best⟩

end RCompress.Zstd.Backward.Post
