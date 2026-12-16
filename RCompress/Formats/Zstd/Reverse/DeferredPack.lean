import RCompress.Formats.Zstd.Reverse.DeferredKey

namespace RCompress.Zstd.Backward.Deferred

def digit (cap low high : Nat) := low+(cap+1)*high
def takeDigit (cap z : Nat) := z%(cap+1)
def removeDigit (cap z : Nat) := z/(cap+1)

theorem get {cap x : Nat} (h : x ≤ cap) (y : Nat) :
    takeDigit cap (digit cap x y) = x ∧ removeDigit cap (digit cap x y) = y := by
  simp [digit,takeDigit,removeDigit,Nat.add_mul_mod_self_left,Nat.add_mul_div_left,
    Nat.div_eq_of_lt (show x < cap+1 by omega),Nat.mod_eq_of_lt (show x < cap+1 by omega)]

theorem digit_range {cap x y n : Nat} (lo : x ≤ cap) (hi : y < n) :
    digit cap x y < (cap+1)*n := by
  have le := Nat.mul_le_mul_left (cap+1) hi
  rw [Nat.mul_succ] at le
  unfold digit;omega

def flag (x : Bool) := if x then 1 else 0

def bits (x y z t f : Bool) :=
  flag x + 2*flag y + 4*flag z + 8*flag t + 16*flag f

theorem splitFlags (x y z t f : Bool) :
    let v := bits x y z t f
    v < 32 ∧ (decide (v%2 = 1)) = x ∧ (decide (v/2%2 = 1)) = y ∧
      (decide (v/4%2 = 1)) = z ∧ (decide (v/8%2 = 1)) = t ∧
      (decide (v/16%2 = 1)) = f := by
  cases x <;> cases y <;> cases z <;> cases t <;> cases f <;> decide +kernel

def Fields.pack (cap : Nat) (s : Fields) :=
  digit cap s.a (digit cap s.b (digit cap s.c (bits s.x s.y s.z s.last s.reverse)))

def unpack (cap n : Nat) : Fields :=
  let p := removeDigit cap n
  let q := removeDigit cap p
  let v := removeDigit cap q
  ⟨takeDigit cap n,takeDigit cap p,takeDigit cap q,decide (v%2 = 1),decide (v/2%2 = 1),
    decide (v/4%2 = 1),decide (v/8%2 = 1),decide (v/16%2 = 1)⟩

def space (cap : Nat) := (cap+1)*((cap+1)*((cap+1)*32))

theorem Fields.bound {cap : Nat} {s : Fields} (ok : s.Fit cap) : s.pack cap < space cap :=
  digit_range ok.1 (digit_range ok.2.1 (digit_range ok.2.2 (splitFlags ..).1))

theorem Fields.inverse {cap : Nat} {s : Fields} (ok : s.Fit cap) :
    unpack cap (s.pack cap) = s := by
  obtain ⟨a,b,c⟩ := ok
  obtain ⟨_,x,y,z,t,f⟩ := splitFlags s.x s.y s.z s.last s.reverse
  simp only [unpack,pack,(get a _).1,(get a _).2,(get b _).1,(get b _).2,(get c _).1,
    (get c _).2,x,y,z,t,f]

def code (cap : Nat) (s : Pattern) := s.fields.pack cap

def recover (cap n : Nat) := (unpack cap n).restore

theorem exact_code {cap : Nat} {s : Pattern} (ok : s.Fits cap) :
    code cap s < space cap ∧ recover cap (code cap s) = s := by
  exact ⟨Fields.bound (Pattern.bounds ok),
    by rw [recover,code,Fields.inverse (Pattern.bounds ok),Pattern.round ok]⟩

end RCompress.Zstd.Backward.Deferred
