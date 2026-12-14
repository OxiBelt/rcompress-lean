import RCompress.Algorithms.GuardSymbols

namespace RCompress.Deflate.Screen.Residual

/-- Each of the two variable families has 45 complete rows of
    eight phases. The other states have forced phases. -/
def rowStart : Nat → Nat
  | 1 => 0
  | 2 => 1
  | 3 => 4
  | 4 => 10
  | 5 => 19
  | 6 => 27
  | 7 => 33
  | _ => 36

def shortRow (n a : Nat) := rowStart n + (10*n-a-1)

def early (n a r : Nat) :=
  let u := a-7*n
  if u < 3 then (if n = 0 then 0 else if n = 1 then 1 else 3*n-3) + u
  else 9+8*shortRow n a+r

def late (a r : Nat) :=
  if a ≤ 30 then a-28
  else if a ≤ 37 then a-35+3
  else if 42 ≤ a ∧ a ≤ 44 then a-42+6
  else if a = 51 then 9
  else
    let row := if a ≤ 40 then a-38 else if a ≤ 50 then a-42 else a-43
    10+8*row+r

def index : Key → Nat
  | .dead => 0
  | .last n lit => 2*n+lit.toNat
  | .short n a r => 7+early n a r
  | .regular a r => 376+late a r

def pureMeter (n u : Nat) : Meter := ⟨n,7*n+u,1+u⟩

def shortMeter (i : Nat) : Meter :=
  if i = 0 then start
  else if i < 3 then pureMeter 1 (i-1)
  else if i < 9 then pureMeter (i/3+1) (i%3)
  else
    let j := (i-9)/8
    let n := if j = 0 then 1 else if j < 4 then 2 else if j < 10 then 3
      else if j < 19 then 4 else if j < 28 then 5 else if j < 36 then 6
      else if j < 42 then 7 else 8
    let off := j-rowStart n
    let d := if off = 0 then 0 else off+1
    ⟨n,10*n-d,(i-9)%8⟩

def lateMeter (i : Nat) : Meter :=
  if i < 9 then pureMeter (4+i/3) (i%3)
  else if i = 9 then pureMeter 7 2
  else
    let row := (i-10)/8
    let a := if row < 3 then row+38 else if row < 9 then row+42 else row+43
    let n := if a ≤ 40 then 5 else if a ≤ 50 then 6 else if a ≤ 60 then 7
      else if a ≤ 70 then 8 else if a ≤ 80 then 9 else 10
    ⟨n,a,(i-10)%8⟩

def representativeAt (i : Nat) : Meter :=
  if i = 0 then ⟨9,90,0⟩
  else if i < 7 then
    let n := 9-i/2
    ⟨n,if i%2 = 1 then 7*n+18 else 10*n,0⟩
  else if i < 376 then shortMeter (i-7) else lateMeter (i-376)

def size := 746
def number (s : Meter) := index (key s)

end RCompress.Deflate.Screen.Residual
