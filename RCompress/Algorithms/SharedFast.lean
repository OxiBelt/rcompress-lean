import RCompress.Algorithms.SharedSelect
import RCompress.Algorithms.SharedArithmetic

namespace RCompress.Deflate.Cache
open LZ

def fastOffer (s : Tail) (pre : List Token) := evaluate (finish (pre.foldl fastStep s)) pre

theorem offered (s : Tail) (pre : List Token) : fastOffer s pre = offer s pre := by
  rw [fastOffer,fast_eq,finish_eq];rfl

def seed (s : Tail) (v : Bind.View) (i : Nat) : Choice :=
  if i = 0 then .old v.raw else
    .new (fastOffer s (opened v.history.toArray v.tokens i))

theorem start {v : Bind.View} {dict : Option Bytes} {k : Nat} {bs x : Bytes}
    (ok : Bind.Source dict k bs v x) (s : Tail) :
    seed s v (Credit.stop limits v.tokens) = initial s v := by
  unfold seed initial
  have e : Credit.stop limits v.tokens = 0 ↔ (Credit.bill v.tokens).seed = 0 := by
    rw [Credit.stop_eq ok.widen,Credit.free,Nat.le_zero]
  simp only [e,offered]

def hold (c : Choice) := (price c,c)

def improve (s : Tail) (xs : Bytes) (current : Nat × Choice) (parser : Training.Source) :=
  let next := hold (.new (fastOffer s (parser.tokens [] xs)))
  if current.1 ≤ next.1 then current else next

theorem single (s : Tail) (xs : Bytes) (prior : Choice) (parser : Training.Source) :
    improve s xs (hold prior) parser = hold (minOn price prior (build s xs parser)) := by
  simp only [improve,hold,offered,minOn,build];split <;> simp_all only [↓reduceIte]

theorem fold (s : Tail) (xs : Bytes) (prior : Choice) (menu : List Training.Source) :
    menu.foldl (improve s xs) (hold prior) =
      hold ((prior::menu.map (build s xs)).minOn price (by simp)) := by
  induction menu generalizing prior with
  | nil => rfl
  | cons head tail ih =>
    rw [List.foldl_cons,single,ih,List.map_cons,List.minOn_cons_cons]

def solve (menu : List Training.Source) (v : Bind.View) (i : Nat)
    (xs : Bytes) (rest : List Token) : Bytes :=
  let shared := stats rest
  let old := hold (seed shared v i)
  let best := menu.foldl (improve shared xs) old
  write rest best.2

def optimized (menu : List Training.Source) (v : Bind.View) :=
  let i := Credit.stop limits v.tokens
  match Live.expand Tape.splitEngine 32768 v.history Refresh.limit (v.tokens.take i) with
  | none => Detach.chooseRaw v
  | some xs => solve menu v i xs (v.tokens.drop i)

theorem equivalent {v : Bind.View} {dict : Option Bytes} {k : Nat} {bs x : Bytes}
    (ok : Bind.Source dict k bs v x) (menu : List Training.Source) :
    optimized menu v = Refresh.pick menu v := by
  rw [← same ok menu,optimized,select,Refresh.stage]
  cases Live.expand Tape.splitEngine 32768 v.history Refresh.limit
    (v.tokens.take (Credit.stop limits v.tokens)) with
  | none => rfl
  | some x =>
    simp only [Option.map_some,solve,stats_eq,fold,start ok,scheduled]
    rfl

def fastGzip (options : List Training.Source) (dict : Option Bytes) (refill k : Nat) (bs : Bytes) :=
  (Bind.read dict refill k bs).map fun v => Repack.gFrame v.info (optimized options v)

theorem identical (options : List Training.Source) (dict : Option Bytes)
    (refill k : Nat) (bs : Bytes) :
    fastGzip options dict refill k bs = Refresh.gzip options dict refill k bs := by
  rw [fastGzip,Refresh.gzip]
  cases h : Bind.read dict refill k bs with
  | none => rfl
  | some s =>
    obtain ⟨_,valid⟩ := Bind.read_iff.mp h
    rw [Option.map_some,Option.map_some,equivalent valid]

end RCompress.Deflate.Cache
