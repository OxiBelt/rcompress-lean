import RCompress.Cost.FloorCosts

namespace RCompress.Deflate.Coupled.Band
open RCompress.Deflate.Dynamic RCompress.Deflate.Dynamic.Floor Wire PrefixCode

def Deep (n space fee : Nat) :=
  0 < space ∧ (64 ≤ space ∨ n ≤ fee) ∧ (32 ≤ space ∨ 2*n ≤ fee)

theorem deep {n w : Nat} (live : 0 < w) (seen : 0 < n) :
    Deep n (area w) (excess n w) := by
  have charged := (Floor.account (n := n) (fun _ => live)).2 seen
  refine ⟨charged.1,charged.2.1,?_⟩
  by_cases one : w = 1
  · subst w;left;decide
  by_cases two : w = 2
  · subst w;left;decide
  right
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_left n (by omega)

variable {d r l z a b c e x y w u : Nat}

def fork (d r l : Nat) := d+r+l+min (d+r) (min (r+l) (d+l))

theorem subtree (fit : a+b+c ≤ 64) (f : Deep d a x) (g : Deep r b y)
    (h : Deep l c w) : fork d r l ≤ x+y+w := by
  unfold Deep at *
  unfold fork
  omega

def tax (d r l z : Nat) :=
  min (d+r+l+z) (min (fork r l z) (min (fork d l z) (min (fork d r z) (fork d r l))))

theorem charge (fit : a+b+c+e ≤ 128) (f : Deep d a x) (g : Deep r b y)
    (h : Deep l c w) (i : Deep z e u) : tax d r l z ≤ x+y+w+u := by
  unfold tax
  rcases f.2.1 with half|low
  · have := subtree (by omega) g h i;omega
  rcases g.2.1 with half|low'
  · have := subtree (by omega) f h i;omega
  rcases h.2.1 with half|low''
  · have := subtree (by omega) f g i;omega
  rcases i.2.1 with half|_
  · have := subtree (by omega) f g h;omega
  omega

theorem exactTax {p : Prices} {s : Totals} (fit : p.fits) (live : s.live p)
    (d : 0 < s.direct) (r : 0 < s.repeats) (l : 0 < s.longs) (z : 0 < s.zeros) :
    s.direct+3*s.repeats+8*s.longs+s.zeros+tax s.direct s.repeats s.longs s.zeros ≤
      s.bill p := by
  have due := charge (a := area p.pos) (b := area p.rep) (c := area p.big)
    (e := area p.small) fit (deep (live.1 d) d) (deep (live.2.1 r) r)
      (deep (live.2.2.1 l) l) (deep (live.2.2.2 z) z)
  rw [Totals.bill,Nat.mul_add,Nat.mul_add,(Floor.account live.1).1,(Floor.account live.2.1).1,
    (Floor.account live.2.2.1).1,(Floor.account live.2.2.2).1]
  omega

theorem eight (first : 2 ≤ d) (next : 2 ≤ r) (third : 2 ≤ l) (last : 1 ≤ z)
    (one : 5 ≤ d+r) : 8 ≤ tax d r l z := by
  unfold tax fork
  omega

def Achieved (s : Totals) (k : Nat) :=
  ∃ p : Prices, p.fits ∧ s.live p ∧ s.bill p = s.direct+3*s.repeats+8*s.longs+s.zeros+k

private theorem choose {s : Totals} {i j : Nat} (a : Achieved s i) (b : Achieved s j) :
    Achieved s (min i j) := by
  rcases Nat.le_total i j with h|h
  · rwa [Nat.min_eq_left h]
  · rwa [Nat.min_eq_right h]

private theorem branch {s : Totals}
    (a : Achieved s (d+r+l+(d+r))) (b : Achieved s (d+r+l+(r+l)))
    (c : Achieved s (d+r+l+(d+l))) : Achieved s (fork d r l) := by
  have addMin (x y t : Nat) : x+min y t = min (x+y) (x+t) := by omega
  rw [fork,addMin,addMin]
  exact choose a (choose b c)

/-- The lower bound is sharp over the four abstract prices. This
    construction makes no assertion about a particular HCLEN. -/
theorem realize (s : Totals) :
    Achieved s (tax s.direct s.repeats s.longs s.zeros) := by
  apply choose
  · exact ⟨⟨2,2,2,2⟩,by unfold Prices.fits;decide,by simp [Totals.live],by simp [Totals.bill];omega⟩
  refine choose (branch ?_ ?_ ?_) (choose (branch ?_ ?_ ?_)
    (choose (branch ?_ ?_ ?_) (branch ?_ ?_ ?_)))
  · exact ⟨⟨1,3,3,2⟩,by unfold Prices.fits;decide,by simp [Totals.live],by simp [Totals.bill];omega⟩
  · exact ⟨⟨1,2,3,3⟩,by unfold Prices.fits;decide,by simp [Totals.live],by simp [Totals.bill];omega⟩
  · exact ⟨⟨1,3,2,3⟩,by unfold Prices.fits;decide,by simp [Totals.live],by simp [Totals.bill];omega⟩
  · exact ⟨⟨3,1,3,2⟩,by unfold Prices.fits;decide,by simp [Totals.live],by simp [Totals.bill];omega⟩
  · exact ⟨⟨2,1,3,3⟩,by unfold Prices.fits;decide,by simp [Totals.live],by simp [Totals.bill];omega⟩
  · exact ⟨⟨3,1,2,3⟩,by unfold Prices.fits;decide,by simp [Totals.live],by simp [Totals.bill];omega⟩
  · exact ⟨⟨3,3,1,2⟩,by unfold Prices.fits;decide,by simp [Totals.live],by simp [Totals.bill];omega⟩
  · exact ⟨⟨2,3,1,3⟩,by unfold Prices.fits;decide,by simp [Totals.live],by simp [Totals.bill];omega⟩
  · exact ⟨⟨3,2,1,3⟩,by unfold Prices.fits;decide,by simp [Totals.live],by simp [Totals.bill];omega⟩
  · exact ⟨⟨3,3,2,1⟩,by unfold Prices.fits;decide,by simp [Totals.live],by simp [Totals.bill];omega⟩
  · exact ⟨⟨2,3,3,1⟩,by unfold Prices.fits;decide,by simp [Totals.live],by simp [Totals.bill];omega⟩
  · exact ⟨⟨3,2,3,1⟩,by unfold Prices.fits;decide,by simp [Totals.live],by simp [Totals.bill];omega⟩

end RCompress.Deflate.Coupled.Band
