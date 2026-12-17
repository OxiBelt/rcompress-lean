import RCompress.Formats.Container.Rolling.EarlyPreview

import RCompress.Formats.Container.Channel

namespace RCompress.Container.Rolling
open RCompress.Brotli RCompress.Brotli.Growth
open RCompress.LZ.Reservation.Scheduled RCompress.Wire

/-- The fixed credit is the sum of the remaining budget and the
    output already requested from this compressed channel. -/
structure Reader where
  settings : Settings
  flow : Flow settings
  claimed : Nat
  pending : Pending

def start (policy : Strategy) (limit : Nat) (ctx : ContextTables) (src : Sources)
    (ext : Bool) : Reader :=
  ⟨⟨policy,limit⟩,Growth.begin _ ctx src ext,0,{}⟩

structure Linked (k : Nat) (a : Reader) (b : Channel) : Prop where
  cap : a.settings.limit = k+b.sent
  count : a.claimed = b.sent
  tracks : Growth.Tracks b.cursor.stage.buffer.toList a.flow b.cursor
  clear : a.flow.out = #[]
  kept : a.pending.view = portion b.cursor.stage.buffer.toList b.sent (origin a.flow.state)

theorem begin (policy : Strategy) (limit : Nat) (ctx : ContextTables) (src : Sources)
    (ext : Bool) : Linked limit (start policy limit ctx src ext) (Channel.init ctx src ext) :=
  ⟨rfl,rfl,⟨.start,rfl⟩,rfl,rfl⟩

theorem bytes {q : Settings} {f : Flow q} {r : Resume.Cursor} {sent : Bytes}
    (ok : Growth.Tracks sent f r) :
    r.stage.buffer.toList = sent++f.out.toList := by
  have eq := Study.aligned ok
  cases r with
  | mk s bits => cases s <;> exact eq

variable {q : Settings} {f : Flow q} {r : Resume.Cursor} {sent : Bytes}

theorem drainTracks (ok : Growth.Tracks sent f r) :
    Growth.Tracks r.stage.buffer.toList (Trim.drain f) r := by
  rw [Trim.drainEq,bytes ok]
  exact ok.drain

theorem availableBefore (ok : Growth.Tracks sent f r) {lo : Nat} (fit : origin f.state ≤ lo)
    (hi : Nat) : fetch f.state.stored.tape f.state.stored.size lo hi =
      portion r.stage.buffer.toList lo hi := by
  obtain ⟨cap,held⟩ := source ok.1
  have eq : r.stage.buffer.toList.length = f.state.stored.size := by
    rw [Array.length_toList,Resume.Stage.size,ok.1.size]
  rw [← eq]
  apply exactFetch held
  rw [eq,available]
  exact fit

end RCompress.Container.Rolling
