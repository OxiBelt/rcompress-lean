import RCompress.Formats.Brotli.Fill

namespace RCompress.Brotli.SwitchRule
open Wire Uniform

inductive Lane where
  | literal
  | command
  | distance
  deriving Repr, BEq, DecidableEq

def pair : Bits := low 2 1 ++ simpleBits 4 [2,3] false

def switched : Bits :=
  putSmallCount 2 ++ pair ++ leaf 26 0 ++ low 2 0

def opening (lane : Lane) : Bits :=
  let l := lane == .literal
  let i := lane == .command
  (if l then switched else [false]) ++
  (if i then switched else [false]) ++
  (if lane == .distance then switched else [false]) ++
  low 2 0 ++ low 4 0 ++ low (if l then 4 else 2) 0 ++ [false,false] ++
  leaf 256 65 ++ leaf 704 136 ++ (if i then leaf 704 136 else []) ++ leaf 64 16

def event (one : Bool) := one :: (low 2 0 ++ [false])

/-- Each of three commands inserts A and copies two at distance
    one. The other symbols are singletons, so either switch is
    the next visible bit in its command, in any category. -/
def wire (lane : Lane) (x y : Bool) :=
  pack ([false] ++ finalHeader 9 ++ opening lane ++ [false] ++ event x ++ event y)

def stream (lane : Lane) (x y : Bool) : String :=
  let name := match lane with
    | .literal => "literal"
    | .command => "command"
    | .distance => "distance"
  name ++ toString x.toNat ++ toString y.toNat

def examples : List Lane := [.literal,.command,.distance]

end RCompress.Brotli.SwitchRule
