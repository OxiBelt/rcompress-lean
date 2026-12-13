import RCompress.Formats.Brotli.RollingRead

namespace RCompress.Brotli.Rolling
open Wire

def Working (u : State) := ∃ sent s, Rel sent u s

structure Cursor where
  state : State
  suffix : Bits
  live : Working state

def start (ctx : ContextTables) (src : Sources) (ext : Bool) : Cursor :=
  ⟨.start ctx src ext,[],⟨_,_,.start⟩⟩

def progress (u v : State) (bs more : Bits) :=
  if u.stored.size < v.stored.size then true
  else if v.rank < u.rank then true
  else decide (more.length < bs.length)

variable {sent : Bytes} {u v : State} {s t : Resume.Stage} {bs r : Bits} {k : Nat}

theorem progress_eq (initial : Rel sent u s) (next : Rel sent v t) (bs r : Bits) :
    progress u v bs r = Resume.moves s t bs r := by
  rw [progress,Resume.moves,initial.size,next.size,initial.rank,next.rank]

theorem simulates (initial : Rel sent u s) (hit : read u bs = some (v,r)) :
    ∃ t, Resume.read s bs = some (t,r) ∧ Rel sent v t := by
  have h := agreed initial bs
  rw [hit] at h
  generalize Resume.read s bs = y at h ⊢
  cases h with
  | hit ok => exact ⟨_,rfl,ok⟩

theorem Working.transfer (old : Working u) (hit : read u bs = some (v,r)) : Working v := by
  obtain ⟨_,_,ok⟩ := old
  obtain ⟨_,_,next⟩ := simulates ok hit
  exact ⟨_,_,next⟩

theorem decreases (old : Working u) (hit : read u bs = some (v,r))
    (on : v.demand ≤ k ∧ progress u v bs r) :
    Prod.Lex (· < ·) (· < ·) (k-v.stored.size+r.length,v.rank)
      (k-u.stored.size+bs.length,u.rank) := by
  obtain ⟨_,_,ok⟩ := old
  obtain ⟨_,step,next⟩ := simulates ok hit
  rw [next.demand,progress_eq ok next] at on
  rw [ok.size,next.size,ok.rank,next.rank]
  exact Resume.shorter step on.1 on.2

def pump (k : Nat) (u : State) (bs : Bits) (live : Working u) : Cursor :=
  match hit : read u bs with
  | none => ⟨u,bs,live⟩
  | some (v,r) =>
    if _on : v.demand ≤ k ∧ progress u v bs r then pump k v r (live.transfer hit)
    else ⟨u,bs,live⟩
termination_by (k-u.stored.size+bs.length,u.rank)
decreasing_by exact decreases live hit _on

def Tracks (sent : Bytes) (c : Cursor) (d : Resume.Cursor) :=
  Rel sent c.state d.stage ∧ c.suffix = d.suffix

theorem tracked {u : State} {s : Resume.Stage} (k : Nat) (ok : Rel sent u s) (bs : Bits) (live : Working u) :
    Tracks sent (pump k u bs live) (Resume.pump k s bs) := by
  rw [pump]
  split
  next miss =>
    have h := agreed ok bs
    rw [miss] at h
    generalize eq : Resume.read s bs = y at h
    cases h
    rw [Resume.pump_none eq]
    exact ⟨ok,rfl⟩
  next v r hit =>
    obtain ⟨t,step,next⟩ := simulates ok hit
    rw [Resume.pump_step step,← progress_eq ok next,← next.demand]
    split
    next gate =>
      exact tracked k next r _
    next gate =>
      exact ⟨ok,rfl⟩
termination_by (k-u.stored.size+bs.length,u.rank)
decreasing_by apply decreases live <;> assumption

end RCompress.Brotli.Rolling
