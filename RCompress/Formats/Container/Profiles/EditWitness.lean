import RCompress.Formats.Container.Profiles.FlagStream

namespace RCompress.Container.Profiles
open RCompress.Container.Stream

def touched : Nat → Bytes → Nat
  | 0,_ => 0
  | _+1,[] => 0
  | 1,_::_ => 1
  | k+2,_::xs => 1 + touched (k+1) xs

theorem touchCount (k : Nat) (xs : Bytes) : touched k xs = min k xs.length := by
  induction xs generalizing k with
  | nil => cases k <;> simp [touched]
  | cons b xs ih =>
    rcases k with _|_|k
    · simp [touched]
    · rw [touched,List.length_cons];omega
    · rw [touched,ih,List.length_cons];omega

def cost : Nat → List Bytes → Nat
  | 0,_ => 0
  | _+1,[] => 0
  | k+1,x::xs => touched (k+1) x + cost (edit (k+1) x).2 xs

theorem costEq (k : Nat) (parts : List Bytes) : cost k parts = min k parts.flatten.length := by
  induction parts generalizing k with
  | nil => cases k <;> simp [cost]
  | cons xs rest ih =>
    cases k with
    | zero => simp [cost]
    | succ k =>
      rw [cost,touchCount,ih,(advance ..).2,List.flatten_cons,List.length_append]
      omega

theorem outputPrefix (xs ys : Bytes) :
    convert (xs++ys) = convert xs ++ (edit (5-xs.length) ys).1 := by
  rw [← wire,join,wire,(advance ..).2]

theorem pending (x y : Bytes) :
    (convert (x++y)).drop x.length = (edit (5-x.length) y).1 := by
  have drop (a b : Bytes) (n : Nat) (eq : a.length = n) :
      (a++b).drop n = b := by rw [←eq,List.drop_left]
  rw [outputPrefix]
  exact drop _ _ _ (sizes x).1

end RCompress.Container.Profiles
