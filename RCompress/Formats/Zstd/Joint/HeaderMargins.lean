import RCompress.Formats.Zstd.Joint.HeaderHorizons

namespace RCompress.Zstd.Joined.Stored

structure Peak where
  pos : Nat
  value : Int
  deriving Repr, BEq, Inhabited

namespace Peak

variable (f : Nat → Int)

def select (a : Peak) : List Nat → Peak
  | [] => a
  | p::ps =>
    let v := f p
    select (if a.value < v then ⟨p,v⟩ else a) ps

def best : List Nat → Peak
  | [] => ⟨0,f 0⟩
  | a::as => select f ⟨a,f a⟩ as

def Attains (ps : List Nat) (a : Peak) :=
  a.pos ∈ ps ∧ a.value = f a.pos ∧ ∀ p ∈ ps, f p ≤ a.value

theorem next (ps : List Nat) (a : Peak) (exact : a.value = f a.pos) :
    Attains f (a.pos::ps) (select f a ps) := by
  induction ps generalizing a with
  | nil => exact ⟨List.mem_cons_self,exact,by simp [select,exact]⟩
  | cons p ps ih =>
    rw [select]
    split
    next high =>
      obtain ⟨hit,val,all⟩ := ih ⟨p,f p⟩ rfl
      refine ⟨List.mem_cons_of_mem _ hit,val,?_⟩
      intro q mem
      rcases List.mem_cons.mp mem with eq|rest
      · have seen : f p ≤ _ := all _ List.mem_cons_self
        rw [eq,← exact]
        exact Int.le_trans (Int.le_of_lt high) seen
      · exact all _ rest
    next low =>
      obtain ⟨hit,val,all⟩ := ih a exact
      refine ⟨by simp only [List.mem_cons] at hit ⊢;grind,val,?_⟩
      have left := all a.pos List.mem_cons_self
      intro q mem
      rcases List.mem_cons.mp mem with eq|rest
      · rw [eq];exact left
      rcases List.mem_cons.mp rest with eq|later
      · rw [eq];omega
      · exact all _ (List.mem_cons_of_mem _ later)

theorem chosen {ps : List Nat} (live : ps ≠ []) : Attains f ps (best f ps) := by
  cases ps with
  | nil => contradiction
  | cons a as => exact next f as ⟨a,f a⟩ rfl

def Maximum (h : Nat) (a : Peak) :=
  a.pos ≤ h ∧ a.value = f a.pos ∧ ∀ p ≤ h, f p ≤ a.value

end Peak

namespace Meter

def change (c : Meter) (x y p : Nat) : Int := (c.pay (x+p) : Int) - c.pay (y+p)

def margin (c : Meter) (x y h : Nat) := Peak.best (c.change x y) (c.trials x h)

theorem highest (c : Meter) (x y h : Nat) :
    Peak.Maximum (c.change x y) h (c.margin x y h) := by
  obtain ⟨hit,amount,ok⟩ := Peak.chosen (c.change x y)
    (ps := c.trials x h) (by simp [trials])
  refine ⟨c.inside hit,amount,?_⟩
  intro p small
  obtain ⟨q,seen,le,eq⟩ := c.reaches (n := x) small
  apply Int.le_trans _ (ok _ seen)
  have := c.ordered (Nat.add_le_add_left le y)
  simp only [change,eq]
  omega

theorem threshold (c : Meter) (x a y b h : Nat) :
    (a : Int) + (c.margin x y h).value ≤ b ↔
      ∀ p ≤ h, a + c.pay (x+p) ≤ b + c.pay (y+p) := by
  obtain ⟨pos,same,high⟩ := highest c x y h
  constructor
  · intro le p hp
    have top := high p hp
    unfold change at top
    omega
  · intro all
    have atPos := all _ pos
    unfold change at same
    omega

theorem at_zero (c : Meter) (x y : Nat) :
    (c.margin x y 0).value = c.change x y 0 := by
  obtain ⟨pos,same,_⟩ := highest c x y 0
  rw [same,Nat.eq_zero_of_le_zero pos]

end Meter

end RCompress.Zstd.Joined.Stored
