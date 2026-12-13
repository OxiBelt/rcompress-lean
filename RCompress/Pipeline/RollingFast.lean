import RCompress.Pipeline.RollingAdvance

namespace RCompress.Brotli.Rolling
open Wire

variable {k : Nat} {u v : State} {bs r : Bits}

theorem stays (live : Working u) (stay : advance k u bs = .pause v r) : Working v :=
  (paused live stay).1 ▸ live

theorem goes (live : Working u) (go : advance k u bs = .more v r) : Working v :=
  live.transfer (progressing live go).1

theorem decrease (live : Working u) (go : advance k u bs = .more v r) :
    Prod.Lex (· < ·) (· < ·) (k-v.stored.size+r.length,v.rank)
      (k-u.stored.size+bs.length,u.rank) :=
  decreases live (progressing live go).1 (progressing live go).2

def execute (k : Nat) (u : State) (bs : Bits) (live : Working u) : Cursor :=
  match got : advance k u bs with
  | .pause v r => ⟨v,r,stays live got⟩
  | .more v r => execute k v r (goes live got)
termination_by (k-u.stored.size+bs.length,u.rank)
decreasing_by exact decrease live got

theorem executed (k : Nat) (u : State) (bs : Bits) (live : Working u) :
    execute k u bs live = pump k u bs live := by
  rw [execute]
  split
  next v r stay =>
    obtain ⟨rfl,rfl,eq⟩ := paused live stay
    exact eq.symm
  next v r go =>
    rw [executed]
    obtain ⟨hit,gate⟩ := progressing live go
    conv => rhs;rw [pump]
    split
    next miss => rw [hit] at miss;contradiction
    next got =>
      rw [hit] at got
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj got)
      split
      · rfl
      · contradiction
termination_by (k-u.stored.size+bs.length,u.rank)
decreasing_by apply decrease live;assumption

def Cursor.feed (c : Cursor) (limit : Nat) (xs : Bytes) :=
  execute limit c.state (c.suffix ++ unpack xs) c.live

@[csimp] theorem optimized : Cursor.receive = Cursor.feed := by
  funext c limit xs;exact (executed ..).symm

end RCompress.Brotli.Rolling
