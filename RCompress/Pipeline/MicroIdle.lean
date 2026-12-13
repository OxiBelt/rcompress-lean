import RCompress.Pipeline.MicroDrive

namespace RCompress.Brotli.Micro
open Wire Rolling

variable {k : Nat} {sent : Bytes} {f : Bytes → Option Bytes} {u : Node} {v : View}

def Idle (k : Nat) (sent : Bytes) (f : Bytes → Option Bytes) (c : Cursor k) :=
  ∃ v, Sim k sent c.node v ∧ f = Future k v c.suffix ∧ Quiet k c.suffix v

def Represents (k : Nat) (sent : Bytes) (f : Bytes → Option Bytes) (c : Option (Cursor k)) :=
  match c with
  | none => ∀ ys, f ys = none
  | some d => Idle k sent f d

theorem working {s : State} (live : Ready k (.outer s)) : Working s := by
  obtain ⟨_,_,sim⟩ := live
  cases sim with
  | outer ok => exact ⟨_,_,ok⟩

theorem lifted {s : State} (ok : Working s) (cap : s.demand ≤ k) : Ready k (.outer s) := by
  obtain ⟨_,_,rel⟩ := ok
  rw [rel.demand] at cap
  exact ⟨_,_,.outer rel cap⟩

def lift (k : Nat) (c : Rolling.Cursor) : Option (Cursor k) :=
  if bound : c.state.demand ≤ k then
    some ⟨.outer c.state,c.suffix,lifted c.live bound⟩
  else none

def Cursor.clip (c : Cursor k) : Option (Cursor k) :=
  match eq : c.node with
  | .inner .. => some c
  | .outer s =>
    let base := Rolling.Cursor.mk s c.suffix (working (eq ▸ c.valid))
    (Rolling.clip base).bind (lift k)

theorem liftGood {d : Rolling.Cursor} {s : Resume.Cursor}
    (ok : Tracks sent d s) (safe : Raw.Safe k s) (equal : ∀ xs, f xs = Raw.future k s xs) :
    Represents k sent f (lift k d) := by
  have le : d.state.demand ≤ k := by rw [ok.1.demand];exact safe.fit
  rw [lift,dite_eq_left le]
  refine ⟨.outer s.stage,.outer ok.1 safe.fit,?_,?_⟩
  · funext xs;rw [equal,Raw.future,Resume.Cursor.feed,Future,result,ok.2]
  · rw [ok.2];exact safe.normal

theorem normalize {c : Cursor k} (ready : Idle k sent f c) :
    Represents k sent f c.clip := by
  obtain ⟨u,bs,live⟩ := c
  obtain ⟨v,sim,eq,quiet⟩ := ready
  dsimp only at *
  cases sim with
  | inner rel cap => exact ⟨_,.inner rel cap,eq,quiet⟩
  | @outer a s rel cap =>
    let old := Rolling.Cursor.mk a bs (working live)
    let prior := Resume.Cursor.mk s bs
    have correct := agrees (f := prior) (c := old) ⟨cap,quiet⟩ ⟨rel,rfl⟩
    change Represents k sent f ((Rolling.clip old).bind (lift k))
    cases cut : Rolling.clip old with
    | none =>
      rw [cut] at correct
      rw [eq];exact correct
    | some d =>
      rw [cut] at correct
      obtain ⟨g,track,safe,agree⟩ := correct
      rw [eq];exact liftGood track safe agree

theorem Ready.drain (ok : Ready k u) : Ready k u.drain := by
  obtain ⟨_,_,rel⟩ := ok
  exact ⟨_,_,rel.drain⟩

def Cursor.drain (c : Cursor k) : Cursor k := ⟨c.node.drain,c.suffix,c.valid.drain⟩

theorem Idle.drain {c : Cursor k} (ok : Idle k sent f c) :
    Idle k (sent++c.node.out.toList) f c.drain := by
  obtain ⟨_,rel,eq,quiet⟩ := ok
  exact ⟨_,rel.drain,eq,quiet⟩

end RCompress.Brotli.Micro
