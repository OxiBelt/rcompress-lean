import RCompress.Formats.Zstd.Reverse.DemandDistinct

namespace RCompress.Zstd.Backward
open LZ

abbrev Tagged := Token × Nat

def compile : List Tagged → Packed
  | [] => openKey
  | (t,v)::ts => advance t v (compile ts)

theorem unfold (x : Tagged) (xs : List Tagged) :
    expand (compile (x::xs)) = (expand (compile xs)).prepend x.1 x.2 := by
  cases x;exact advances ..

namespace Construct

/-- Prepend a literal followed by a match. Value three at the positive
    boundary fixes the third coordinate. An explicit value leaves it free. -/
def write (fallback : Nat) (z : Option Nat) (tail : List Tagged) :=
  (Token.lit 0,0) :: (Token.copy (z.getD fallback) 3,
    if z.isSome then 3 else fallback+3) :: tail

def tagged (k : Link) (x y z : Option Nat) : Packed := some (⟨x,y,z⟩,k)

variable {d : Nat} {s : List Tagged} {x y z : Option Nat}

theorem update (pos : 0 < d) (prev : compile s = tagged .same none x y) (z : Option Nat) :
    compile (write d z s) = tagged .same x y z := by
  rw [write,compile,advance,unfold,prev]
  cases z with
  | none =>
    have tag : select 1 d (d+3) = some .push := by
      rw [select,ite_eq_right (by omega : d+3 ≠ 1),ite_eq_right (by omega : d+3 ≠ 2),
        ite_eq_right (by omega : d+3 ≠ 3),ite_eq_left rfl]
    simp [tagged,expand,derive,Boundary.prepend,earlier,annotate,pull,tag,Move.pull,fits,pos,
      pack,normalize]
  | some k =>
    simp [tagged,expand,derive,Boundary.prepend,earlier,annotate,pull,select,Move.pull,fits,
      pack,normalize]

def two (d : Nat) (y z : Option Nat) := write d z (write d y [])

theorem built (pos : 0 < d) (y z : Option Nat) :
    compile (two d y z) = tagged .same none y z :=
  update pos (update pos (s := []) (x := none) (y := none) rfl y) z

def make (d : Nat) (q : Cube) : Link → List Tagged
  | .same => write d q.third (two d q.first q.second)
  | .firstPair => (.copy (q.first.getD d) 3,1) :: two d q.second q.third
  | .lastPair => (.copy (q.second.getD d) 3,2) :: two d q.first q.third
  | .minus => (.copy (q.third.getD d) 3,3) :: two d q.first q.second

theorem realize (pos : 0 < d) (q : Cube) (k : Link) (live : Kinded q k) :
    compile (make d q k) = some (q,k) := by
  have stable := Alphabet.stable live
  obtain ⟨x,y,z⟩ := q
  cases k with
  | same => exact update pos (built pos _ _) _
  | firstPair =>
    obtain ⟨a,rfl⟩ := Option.isSome_iff_exists.mp (show x.isSome from live.1)
    rw [make,compile,advance,built pos]
    change some (_,normalize _ .firstPair) = _
    simp only [Option.getD_some,stable]
  | lastPair =>
    obtain ⟨a,rfl⟩ := Option.isSome_iff_exists.mp (show y.isSome from live.1)
    rw [make,compile,advance,built pos]
    change some (_,normalize _ .lastPair) = _
    simp only [Option.getD_some,stable]
  | minus =>
    obtain ⟨a,rfl⟩ := Option.isSome_iff_exists.mp (show z.isSome from live)
    rw [make,compile,advance,built pos]
    change some (_,normalize _ .minus) = _
    simp only [Option.getD_some,stable]

def allowed (p : Nat → Prop) (ts : List Tagged) := ∀ x ∈ ts, Fits p x.1

theorem belongs {p : Nat → Prop} (fallback : p d) (member : InField p x) :
    p (x.getD d) := by
  cases x with
  | none => exact fallback
  | some v => exact member v rfl

theorem domain {p : Nat → Prop} (fallback : p d) {q : Cube} (ok : q.Inside p) (k : Link) :
    allowed p (make d q k) := by
  have a := belongs fallback ok.1
  have b := belongs fallback ok.2.1
  have c := belongs fallback ok.2.2
  cases k <;> simp [make,write,two,allowed,Fits,a,b,c]

theorem size (d : Nat) (q : Cube) (k : Link) : (make d q k).length ≤ 6 ∧
    ((make d q k).map (fun x => x.1.size)).sum ≤ 12 ∧
    ((make d q k).map (fun x => (match x.1 with | .copy .. => 1 | .lit _ => (0 : Nat)))).sum = 3 := by
  cases k <;> simp [make,write,two,Token.size]

end Construct
end RCompress.Zstd.Backward
