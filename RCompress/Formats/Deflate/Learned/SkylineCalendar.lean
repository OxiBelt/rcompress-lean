import RCompress.Formats.Deflate.Learned.SkylineNetwork
import RCompress.Formats.Deflate.JointScanBound

namespace RCompress.Deflate.Learned.Skyline.Schedule
open LZ Wave Wave.Joint RCompress.Deflate.Dynamic JointFixed.Calendar

inductive Method where
  | scalar
  | tree
  deriving Repr, BEq, DecidableEq

def readout (b : Books) (w : Nat) (q : Bank.State) : Method → List Nat
  | .scalar => frontier b w (Bank.compact q)
  | .tree => (Network.tree b w 5 q.toList).emit 0 29

def present (b : Books) (n : Nat) := decide (0 < PrefixCode.width b.literals (lengthSymbol n))

def emit (b : Books) (w n : Nat) (q : Bank.State) (m : Method) :=
  if present b n then (readout b w q m).map (fun d => Token.copy d n) else []

structure State where
  bank : Bank.State
  tokens : List Token

def run (b : Books) (w top : Nat) (q : Table) (m : Method) : Nat → State
  | 0 => ⟨Bank.empty w,[]⟩
  | k+1 =>
    let old := run b w top q m k
    let n := top-k
    let next := (read q n).foldl (Bank.write b w) old.bank
    ⟨next,emit b w n next m ++ old.tokens⟩

variable (b : Books) (w top : Nat) (q : Table) (m : Method)

theorem bank (k : Nat) :
    (run b w top q m k).bank = Bank.build b w (active top q k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [run,JointFixed.Calendar.active,Bank.build,List.foldl_append]
    simp only [ih,Bank.build]

theorem extract (ds : List Nat) :
    readout b w (Bank.build b w ds) m = Skyline.select b w ds := by
  cases m with
  | scalar => rfl
  | tree => exact Network.scalar ..

def bucket (b : Books) (w top : Nat) (q : Table) (n : Nat) :=
  Skyline.select b w (active top q (top+1-n))

theorem advance (k : Nat) :
    (run b w top q m (k+1)).tokens =
    (if present b (top-k) then
      (Skyline.select b w (active top q (k+1))).map (fun d => Token.copy d (top-k)) else [])
      ++ (run b w top q m k).tokens := by
  have step : (read q (top-k)).foldl (Bank.write b w) (run b w top q m k).bank =
      Bank.build b w (active top q (k+1)) := bank b w top q m (k+1)
  rw [run]
  simp only [step,emit,extract]

theorem equal (k : Nat) :
    (run b w top q m k).tokens = (run b w top q .scalar k).tokens := by
  induction k with
  | zero => rfl
  | succ k ih => rw [advance,advance b w top q .scalar,ih]

end RCompress.Deflate.Learned.Skyline.Schedule
