import RCompress.Formats.Zstd.Reverse.MergeEndpoint

namespace RCompress.Zstd.Backward.Fuse.Tie
open LZ Wave Wave.Joint

def path := ([0,1,2,3,4] : Bytes).map Token.lit ++ [.copy 5 4,.copy 4 5]
def source : Bytes := [0,1,2,3,4,0,1,2,3,0,1,2,3,0]
def task := Joined.Request.full source 11 4
def r := Search.Wire.fresh task
def finish : Repeats := ⟨4,5,1⟩
def paid (ts : List Token) (vs : List Nat) := Backward.price false (fill ts vs)
def payload (v : Nat) := Search.serialize path [8,v]

def check (ts : List Token) :=
  (assignments initial (asks 0 ts)).all fun z => decide (107 ≤ paid ts z.1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
theorem census : (LZ.enumerate Group.limits [] source).all check := by decide +kernel

def same (v : Nat) := ([8,v],finish) ∈ assignments initial (asks 0 path) ∧
  paid path [8,v] = 107 ∧ (payload v).length = 13

set_option maxRecDepth 4096 in
theorem facts : Expands Group.limits [] path source ∧ same 2 ∧ same 3 ∧
    payload 2 ≠ payload 3 ∧ Direct.Period.cost 4 131071 path = 4 ∧
    Direct.Immediate.issues 4 source = 4 ∧ (selectBlock true source).bytes.length = 17 := by
  rw [← LZ.decode_iff]
  unfold same
  decide +kernel

variable {p : Price} {v : Nat}

theorem fine (hit : Attained r.engine task.work.domain 4 131071 p) :
    Under (107,4) p := by
  obtain ⟨ts,legal,charge,_,prog,_,run,len⟩ := hit
  obtain ⟨tags,t,eq,live,price⟩ := (Search.exact (u := false) (start := initial) legal).mp charge
  have seen := erase live
  rw [eq] at seen
  have all := List.all_eq_true.mp census ts (LZ.mem_enumerate.mpr legal)
  have fee : 107 ≤ paid ts (offsets tags) := of_decide_eq_true
    (List.all_eq_true.mp all _ (assignments_iff.mpr seen))
  have trace := fields live
  rw [eq] at trace
  rw [paid,trace,price] at fee
  have min := Direct.Immediate.cheapest run (Wave.size (prog.read legal))
  rw [len] at min
  exact ⟨fee,Nat.le_trans (Nat.le_of_eq facts.2.2.2.2.2.1.symm) min⟩

theorem scheduled : Post.Scheduled task path 4 := by
  have prog := Rebase.maximal facts.1 (Rebase.window facts.1)
  have ⟨sched,len,_⟩ := Direct.optimal (Direct.live (prog.read facts.1) (by decide : 0 < 4))
  exact ⟨_,prog,_,sched,len.trans ((Direct.Period.result facts.1 (by decide : 0 < 4) _).symm.trans
    facts.2.2.2.2.1)⟩

theorem winner (ok : same v) :
    Realizes initial (asks 0 path) [8,v] finish ∧
    (payload v).length = 13 ∧ Efficient r.engine task.work.domain 4 131071 (107,4) := by
  have realized := assignments_iff.mp ok.1
  refine ⟨realized,ok.2.2,⟨path,facts.1,?_,scheduled⟩,fun q h le => le.eq (fine h)⟩
  exact (Search.exact (u := false) (start := initial) facts.1).mpr
    ⟨_,_,tokens_fill ..,(recover_path realized).1,ok.2.1⟩

theorem physical (ok : same v) :
    Project.Minimal (Search.Wire.FramePrice task) (22,4) := by
  have live := assignments_iff.mp ok.1
  have possible : Search.Physical r task.work.domain (13,4) :=
    ⟨path,facts.1,_,_,live,ok.2.2,scheduled⟩
  refine ⟨⟨(16,4),.inr ⟨_,possible,by decide,rfl⟩,rfl⟩,?_⟩
  rintro _ ⟨q,choices,rfl⟩ le
  rcases choices with ⟨b,plain,_,size,_⟩|⟨u,real,_,rfl⟩
  · have h : (selectBlock true source).bytes.length ≤ b.bytes.length := select_min plain true
    rw [facts.2.2.2.2.2.2,size] at h
    have top : 6+q.1 ≤ 22 := le.1
    omega
  · obtain ⟨k,fee,legal⟩ := Search.reach (r := r) (fun _ h => h)
      (by decide +kernel) real
    have ⟨bytes,issues⟩ := fine legal
    simp only at bytes issues
    exact le.eq ⟨show 22 ≤ 6+(3+u.1) by omega,issues⟩

end RCompress.Zstd.Backward.Fuse.Tie
