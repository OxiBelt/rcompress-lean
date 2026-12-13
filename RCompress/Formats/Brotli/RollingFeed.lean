import RCompress.Formats.Brotli.RollingPump

namespace RCompress.Brotli.Rolling
open Wire

def Cursor.receive (c : Cursor) (limit : Nat) (xs : Bytes) :=
  pump limit c.state (c.suffix ++ unpack xs) c.live

def Cursor.out (c : Cursor) := c.state.pending

theorem Working.drain {u : State} (ok : Working u) : Working u.drain := by
  obtain ⟨_,_,live⟩ := ok
  exact ⟨_,_,live.drain⟩

def Cursor.drain (c : Cursor) : Cursor := ⟨c.state.drain,c.suffix,c.live.drain⟩

def Cursor.finish (c : Cursor) :=
  match c.state with
  | .done .. => decide (Resume.EndFill c.suffix)
  | _ => false

variable {sent : Bytes} {c : Cursor} {f : Resume.Cursor}

theorem Tracks.receive (ok : Tracks sent c f) (limit : Nat) (xs : Bytes) :
    Tracks sent (c.receive limit xs) (f.feed limit xs) := by
  rw [Cursor.receive,Resume.Cursor.feed,ok.2]
  exact tracked limit ok.1 _ _

theorem Tracks.drain (ok : Tracks sent c f) : Tracks (sent++c.out.toList) c.drain f :=
  ⟨ok.1.drain,ok.2⟩

theorem Tracks.finish (ok : Tracks sent c f) :
    (if c.finish then some (sent++c.out.toList) else none) = f.finish := by
  rcases c with ⟨u,r,_⟩
  rcases f with ⟨s,l⟩
  obtain ⟨rel,eq⟩ := ok
  dsimp only at eq rel
  subst l
  cases rel with
  | done valid =>
    simp only [Cursor.finish,decide_eq_true_eq,Cursor.out,State.pending,State.stored,
      Resume.Cursor.finish,valid.1.2]
  | _ => rfl

theorem empty (c : Cursor) : c.drain.out = #[] := by
  rcases c with ⟨state,r,_⟩;cases state <;> rfl

theorem bounded (ok : Tracks sent c f) :
    c.drain.state.stored.tape.base.cells.size =
      min c.drain.state.window f.stage.produced ∧ c.drain.out.size = 0 := by
  have low := ok.drain.1.space
  have zero : c.drain.state.pending.size = 0 := by
    change c.drain.out.size = 0;rw [empty];rfl
  have same : (sent++c.out.toList).length = f.stage.produced := by omega
  exact ⟨by rw [low.2.1,same],zero⟩

structure Delivery where
  sent : LZ.Buffer
  cursor : Cursor

def send (limit : Nat) (d : Delivery) (xs : Bytes) : Delivery :=
  let u := d.cursor.receive limit xs
  ⟨d.sent ++ u.out,u.drain⟩

def drainAll (ctx : ContextTables) (src : Sources) (ext : Bool) (limit : Nat) (parts : List Bytes) :=
  parts.foldl (send limit) (Delivery.mk #[] (start ctx src ext))

def Delivery.final (d : Delivery) :=
  if d.cursor.finish then some (d.sent.toList++d.cursor.out.toList) else none

theorem splits (limit : Nat) (parts : List Bytes) (d : Delivery) (f : Resume.Cursor)
    (ok : Tracks d.sent.toList d.cursor f) :
    let out := parts.foldl (send limit) d
    Tracks out.sent.toList out.cursor (f.chunks limit parts) := by
  induction parts generalizing d f with
  | nil => exact ok
  | cons x xs ih =>
    apply ih
    rw [send]
    simp only [Array.toList_append]
    exact (ok.receive _ _).drain

theorem begin_ok (ctx : ContextTables) (src : Sources) (ext : Bool) (k : Nat) :
    Tracks [] (start ctx src ext) ((Resume.start ctx src ext).feed k []) := by
  rw [Resume.Cursor.feed,Resume.pump_none (by rfl)]
  exact ⟨.start,rfl⟩

theorem exact (ctx : ContextTables) (src : Sources) (ext : Bool) (k : Nat) (parts : List Bytes) :
    (drainAll ctx src ext k parts).final = Resume.decode ctx src ext k parts.flatten := by
  have ok := splits k parts (Delivery.mk #[] (start ctx src ext)) _ (begin_ok ctx src ext k)
  rw [Resume.Cursor.splits,List.nil_append] at ok
  exact ok.finish

theorem accepted {ctx : ContextTables} {src : Sources} {ext : Bool} {k : Nat}
    {parts : List Bytes} {xs : Bytes} :
    (drainAll ctx src ext k parts).final = some xs ↔
      xs.length ≤ k ∧ Brotli.Stream ctx src ext parts.flatten xs := by
  rw [exact,Resume.decode_iff]

end RCompress.Brotli.Rolling
