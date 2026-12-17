import RCompress.Formats.Container.Profiles.ConvertedCost

namespace RCompress.Container.Profiles
open RCompress.Container.Stream

/-- The counter includes the byte to toggle. Zero bypasses the tail. -/
def edit : Nat → Bytes → Bytes × Nat
  | 0,xs => (xs,0)
  | k+1,[] => ([],k+1)
  | 1,b::xs => (toggle b::xs,0)
  | k+2,b::xs =>
    let rest := edit (k+1) xs
    (b::rest.1,rest.2)

def carry : Nat → List Bytes → List Bytes
  | 0,parts => parts
  | _+1,[] => []
  | k+1,x::xs =>
    let q := edit (k+1) x
    q.1::carry q.2 xs

theorem advance (n : Nat) (x : Bytes) :
    (edit n x).1.length = x.length ∧ (edit n x).2 = n-x.length := by
  induction x generalizing n with
  | nil => cases n <;> simp [edit]
  | cons b xs ih =>
    rcases n with _|_|n
    · simp [edit]
    · simp [edit]
    · simp only [edit,List.length_cons,ih _ |>.1,ih _ |>.2,Nat.succ_sub_succ_eq_sub,and_self]

theorem join (n : Nat) (x y : Bytes) :
    (edit n (x++y)).1 = (edit n x).1 ++ (edit (edit n x).2 y).1 := by
  induction x generalizing n with
  | nil => cases n <;> rfl
  | cons b xs ih =>
    rcases n with _|_|n
    · rfl
    · rfl
    · simp only [List.cons_append,edit,ih]

theorem carryEq (n : Nat) (parts : List Bytes) :
    (carry n parts).flatten = (edit n parts.flatten).1 ∧
    (carry n parts).map List.length = parts.map List.length := by
  induction parts generalizing n with
  | nil => cases n <;> exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    cases n with
    | zero => exact ⟨rfl,rfl⟩
    | succ n =>
      rw [carry]
      rw [List.flatten_cons,List.flatten_cons,join,(ih _).1,List.map_cons,List.map_cons,
        (advance ..).1,(ih _).2]
      exact ⟨rfl,rfl⟩

theorem wire (xs : Bytes) : (edit 5 xs).1 = convert xs := by
  rcases xs with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨flag,tail⟩⟩⟩⟩⟩ <;> rfl

theorem packetEq (p : Policy) (s : Brotli.Standard) (k cap : Nat) (parts : List Bytes) :
    Extraction.decode (switched p) s k cap (carry 5 parts) =
      Extraction.decode p s k cap parts :=
  capped p s k cap ((carryEq ..).1.trans (wire _))

end RCompress.Container.Profiles
