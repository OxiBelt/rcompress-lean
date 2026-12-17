import RCompress.Formats.Brotli.Snapshots.PackedPalette
import RCompress.Formats.Brotli.Snapshots.EarlyStop
import RCompress.Formats.Brotli.Snapshots.StoredPair

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

namespace Palette

inductive Form where
  | raw
  | ranked
  | direct
  | compact
  deriving Repr, BEq, DecidableEq

inductive Storage where
  | raw (a : Array UInt64)
  | ranked (p : Ordinal.Payload)
  | direct (p : Flat)
  | compact (p : Tight)

def Storage.form : Storage → Form
  | .raw _ => .raw
  | .ranked _ => .ranked
  | .direct _ => .direct
  | .compact _ => .compact

def Storage.load (p : Storage) (i n : Nat) : Option Pair :=
  match p with
  | .raw a => a[i]?.map (unpack n)
  | .ranked a => a.load i n
  | .direct a => (a.load i).map (unpack n)
  | .compact a => (a.load i).map (unpack n)

def Storage.bytes : Storage → Nat
  | .raw a => 8*a.size
  | .ranked p => p.fields.bytes.size
  | .direct p => p.bytes
  | .compact p => p.bytes

def localize (short : Bool) (limit : Nat) (vs : List UInt64) :=
  match Online.build limit vs with
  | none => Storage.raw vs.toArray
  | some s => if short then Storage.compact (tighten s) else Storage.direct (flat s)

@[noinline] def prepare (m : Tile.Layout) (cap : Nat) (method : Form)
    (ws : List Bytes) : Storage :=
  match method with
  | .raw => .raw (labels m ws).toArray
  | .ranked => .ranked (Ordinal.pack ws)
  | .direct => localize false cap (labels m ws)
  | .compact => localize true cap (labels m ws)

theorem localRead (mode : Bool) (k : Nat) (vs : List UInt64) (i n : Nat) :
    (localize mode k vs).load i n = vs[i]?.map (unpack n) := by
  rw [localize]
  cases h : Online.build k vs with
  | none => simp [Storage.load]
  | some s => cases mode <;> simp [Storage.load,flatEq h,tightEq h]

theorem fallback (mode : Bool) (k : Nat) (vs : List UInt64) :
    (localize mode k vs).form = .raw ↔ k < (support vs).length := by
  rw [←Online.failed,localize]
  cases Online.build k vs with
  | none => exact iff_of_true rfl rfl
  | some s => cases mode <;> simp [Storage.form]

theorem present {ws : List Bytes} {i : Nat} {xs : Bytes}
    (hit : ws[i]? = some xs) (short : xs.length ≤ 31)
    (m : Tile.Layout) (k : Nat) (method : Form) :
    (prepare m k method ws).load i xs.length = some (image xs) := by
  have ok := readback m (show xs.length ≤ 32 by omega)
  cases method with
  | ranked => exact Ordinal.atWord hit short
  | raw => simp [prepare,Storage.load,labels,hit,ok]
  | direct | compact => simp only [prepare,localRead,labels,List.getElem?_map,hit,Option.map_some,ok]

theorem absent {ws : List Bytes} {i : Nat} (miss : ws[i]? = none)
    (m : Tile.Layout) (k n : Nat) (method : Form) :
    (prepare m k method ws).load i n = none := by
  cases method with
  | ranked => exact Ordinal.missing miss n
  | raw => simp [prepare,Storage.load,labels,miss]
  | direct | compact => simp only [prepare,localRead,labels,List.getElem?_map,miss,Option.map_none]

end Palette

end RCompress.Brotli.Snapshots
