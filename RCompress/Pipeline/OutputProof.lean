import RCompress.Pipeline.OutputOffer

namespace RCompress.Brotli.Rolling.Quota
open Wire

def measure (k : Nat) (u : State) (bs : Bits) := (k-u.stored.size+bs.length,u.rank)

def short (a b : Nat × Nat) := Prod.Lex (· < ·) (· < ·) a b

theorem combine {a b c : Nat × Nat} (one : short a b) (two : short b c) : short a c := by
  simp only [short,Prod.lex_def] at *
  omega

def Returns (k q : Nat) (sent : Bytes) (target : Resume.Cursor) (fromMeasure : Nat × Nat) :
    Reply → Prop
  | .wait c => Tracks sent c target
  | .output o =>
    q ≤ o.data.size ∧ short (measure k (o.next ()) o.rest) fromMeasure ∧
    ∃ s : Resume.Stage, Rel (sent++o.data.bytes) (o.next ()) s ∧
      Resume.pump k s o.rest = target

variable {u v : State} {s t : Resume.Stage} {bs r : Bits} {k q : Nat} {sent : Bytes}

theorem up {a b : Nat × Nat} {target : Resume.Cursor} {reply : Reply}
    (smaller : short b a) (ok : Returns k q sent target b reply) :
    Returns k q sent target a reply := by
  cases reply with
  | wait => exact ok
  | output => exact ⟨ok.1,combine ok.2.1 smaller,ok.2.2⟩

theorem more (ok : Rel sent u s) (go : advance k u bs = .more v r) :
    ∃ t, Rel sent v t ∧ Resume.pump k t r = Resume.pump k s bs := by
  obtain ⟨hit,cap,on⟩ := progressing ⟨_,_,ok⟩ go
  obtain ⟨t,step,run⟩ := simulates ok hit
  rw [run.demand] at cap
  rw [progress_eq ok run] at on
  exact ⟨_,run,(Resume.pump_more step cap on).symm⟩

theorem changed {a : Bytes} (old : Rel sent v t) (new : Rel a u t) (r : Bits) (k : Nat) :
    measure k u r = measure k v r := by simp [measure,old.size,old.rank,new.size,new.rank]

theorem drive_ok {sent : Bytes} {u : State} {s : Resume.Stage} (k q : Nat)
    (ok : Rel sent u s) (bs : Bits) (live : Working u) :
    Returns k q sent (Resume.pump k s bs) (measure k u bs) (drive k q u bs live) := by
  rw [drive]
  split
  next x r hit =>
    obtain ⟨valid,enough⟩ := ready ok hit
    obtain ⟨t,rel,after⟩ := more ok (ordered hit)
    have plan := valid.endState rel
    refine ⟨enough,?_,t,plan,after⟩
    change short (measure k x.closed r) _
    rw [changed rel plan]
    exact decrease live (ordered hit)
  next v r hit =>
    obtain ⟨rfl,rfl,done⟩ := paused live (pending hit)
    have proof := tracked k ok bs live
    rw [done] at proof;exact proof
  next v r hit =>
    obtain ⟨t,rel,after⟩ := more ok (pending hit)
    rw [← after]
    split
    next enough =>
      have data : (cut v r (goes live (pending hit))).data.bytes = v.pending.toList :=
        List.append_nil _
      have count : (cut v r (goes live (pending hit))).data.size = v.pending.size := rfl
      refine ⟨by rw [count];exact enough,?_,t,?_,rfl⟩
      · change short (measure k v.drain r) _
        rw [changed rel rel.drain];exact decrease live (pending hit)
      · rw [data];exact rel.drain
    next => exact up (decrease live (pending hit)) (drive_ok k q rel r _)
termination_by (k-u.stored.size+bs.length,u.rank)
decreasing_by apply decrease live;apply pending;assumption

end RCompress.Brotli.Rolling.Quota
