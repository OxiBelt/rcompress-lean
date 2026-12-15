import RCompress.Algorithms.Waves.WaveOracle

namespace RCompress.LZ.Wave.Direct

def mode (w : Nat) := Mode.mk w 0

/-- A literal is constrained only by width, a backreference also
    by its source having to precede the current issue. -/
def capacity (w : Nat) : Op → Nat
  | .byte _ => w
  | .back d => min w d

def Fits (w : Nat) (o : Nat) : List Op → Prop
  | [] => True
  | x::xs => o < capacity w x ∧ Fits w (o+1) xs

def accepts (w : Nat) (o : Nat) : List Op → Bool
  | [] => true
  | x::xs => decide (o < capacity w x) && accepts w (o+1) xs

variable {o w : Nat} {xs : List Op} {x : Op}

theorem accepts_iff : accepts w o xs ↔ Fits w o xs := by
  induction xs generalizing o with
  | nil => exact iff_of_true rfl True.intro
  | cons x xs ih => rw [accepts,Fits,Bool.and_eq_true,decide_eq_true_eq,ih]

theorem cap (w : Nat) (x : Op) : capacity w x ≤ w := by
  cases x with
  | byte => exact Nat.le_refl _
  | back => exact Nat.min_le_left ..

theorem lanes : Fits w o xs ↔ ∀ i x, xs[i]? = some x → o+i < capacity w x := by
  induction xs generalizing o with
  | nil => simp [Fits]
  | cons x xs ih =>
    rw [Fits,ih]
    constructor
    · rintro ⟨first,rest⟩ (_|i) y hit
      · cases hit;exact first
      · rw [show o+(i+1) = o+1+i by omega];exact rest _ _ hit
    · intro all
      exact ⟨all 0 _ rfl,fun i y hit => by
        rw [show o+1+i = o+(i+1) by omega]
        exact all (i+1) _ hit⟩

theorem Fits.width (ok : Fits w o xs) (le : o ≤ w) : o+xs.length ≤ w := by
  induction xs generalizing o with
  | nil => exact le
  | cons x xs ih =>
    have next := ih ok.2 (Nat.lt_of_lt_of_le ok.1 (cap ..))
    rw [List.length_cons];omega

theorem Fits.append (ok : Fits w o xs) (fit : o+xs.length < capacity w x) :
    Fits w o (xs++[x]) := by
  induction xs generalizing o with
  | nil => exact ⟨fit,True.intro⟩
  | cons a xs ih =>
    rw [List.length_cons] at fit
    exact ⟨ok.1,ih ok.2 (by omega)⟩

theorem raw {i : Nat} (hit : xs[i]? = some x) :
    i < capacity w x ↔ i < w ∧ parent xs (i+1) = 0 := by
  rw [parent,hit]
  cases x with
  | byte => simp [capacity]
  | back d => simp only [capacity];omega

theorem exact : Allows (mode w) xs ↔ 0 < xs.length ∧ Fits w 0 xs := by
  constructor
  · rintro ⟨pos,size,all⟩
    refine ⟨pos,lanes.mpr ?_⟩
    intro i x hit
    have lt := (List.getElem?_eq_some_iff.mp hit).choose
    rw [Nat.zero_add,raw hit]
    exact ⟨Nat.lt_of_lt_of_le lt size,all (i+1) lt⟩
  · rintro ⟨pos,ok⟩
    refine ⟨pos,by simpa [mode] using ok.width (Nat.zero_le _),?_⟩
    rintro (_|i) h
    · rfl
    have read := List.getElem?_eq_getElem (l := xs) (i := i) (by omega)
    have le := lanes.mp ok i _ read
    rw [Nat.zero_add] at le
    exact ((raw read).mp le).2

end RCompress.LZ.Wave.Direct

namespace RCompress.LZ.Wave.Direct

structure Carry where
  issued : Nat
  used : Nat
  deriving DecidableEq, BEq, Repr, Inhabited

/-- A completely occupied wave has the same future as no open
    wave. The initial state therefore charges zero with used = w. -/
def start (w : Nat) : Carry := ⟨0,w⟩

def offer (a : Carry) (k : Nat) :=
  if a.used < k then Carry.mk a.issued (a.used+1) else ⟨a.issued+1,1⟩

def put (w : Nat) (a : Carry) (x : Op) := offer a (capacity w x)
def scan (w : Nat) (a : Carry) (xs : List Op) := xs.foldl (put w) a
def count (w : Nat) (xs : List Op) := (scan w (start w) xs).issued

def Active (w : Nat) (xs : List Op) := ∀ x ∈ xs, 0 < capacity w x

variable {w : Nat} {xs ys : List Op} {h v : Bytes}

theorem live (run : execute h xs = some v) (wide : 0 < w) : Active w xs := by
  intro x mem
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨_,_,ok⟩ := cursor run hit
  cases x with
  | byte => exact wide
  | back d =>
    rw [Wave.next] at ok
    split at ok
    next good => exact Nat.lt_min.mpr ⟨wide,good.1⟩
    next => contradiction

theorem next_used {a : Carry} {k : Nat} (positive : 0 < k) :
    0 < (offer a k).used ∧ (offer a k).used ≤ k := by
  rw [offer];split <;> dsimp only <;> omega

theorem bounded (ok : Active w xs) (a : Carry) (low : 0 < a.used) (high : a.used ≤ w) :
    0 < (scan w a xs).used ∧ (scan w a xs).used ≤ w := by
  induction xs generalizing a with
  | nil => exact ⟨low,high⟩
  | cons x xs ih =>
    have ⟨valid,rest⟩ := List.forall_mem_cons.mp ok
    have ⟨l,u⟩ := next_used (a := a) valid
    exact ih rest _ l (Nat.le_trans u (cap ..))

theorem append (w : Nat) (a : Carry) (xs ys : List Op) :
    scan w a (xs++ys) = scan w (scan w a xs) ys := List.foldl_append

theorem fits {a : Carry} (ok : Fits w a.used xs) :
    scan w a xs = ⟨a.issued,a.used+xs.length⟩ := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [scan,List.foldl_cons,← scan,put,offer,ite_eq_left ok.1,ih ok.2,List.length_cons]
    simp only [Nat.add_assoc,Nat.add_comm 1]

end RCompress.LZ.Wave.Direct
