import RCompress.Formats.Shared.Words

namespace RCompress.Shared.Affixes
open Wire ByteGrammar

/-- Only nonempty entries are stored, with an implicit final empty
    string occupying the next index. -/
def item (s : Bytes) := UInt8.ofNat s.length :: s
def wire (ss : List Bytes) := ss.flatMap item ++ [0]

def Sized (s : Bytes) := 0 < s.length ∧ s.length < 256

def grammar : Nat → ByteGrammar (List Bytes)
  | 0 => do
    let _ ← magic [0]
    return []
  | k+1 => do
    let n ← u8
    if n = 0 then return []
    let s ← take n
    let ss ← grammar k
    return s::ss

theorem empty (k : Nat) : (grammar k).accepts [] [0] := by
  cases k with
  | zero => exact finish (magic_accept [0]) (pure_ok _)
  | succ k => exact finish (u8_put (by decide : 0 < 256)) (pure_ok _)

theorem raw_iff (k : Nat) : Canonical (grammar k) (boundedList Sized k) wire := by
  intro ss xs
  induction k generalizing ss xs with
  | zero =>
    constructor
    · intro h
      obtain ⟨⟨⟩,a,rfl⟩ := bind_pure.mp h
      exact ⟨by simp [boundedList],tag_iff.mp a⟩
    · rintro ⟨⟨len,_⟩,rfl⟩
      obtain rfl := List.length_eq_zero_iff.mp (by omega : ss.length = 0)
      exact empty _
  | succ k ih =>
    rw [grammar,bind_iff]
    constructor
    · rintro ⟨n,_,_,⟨fit,rfl⟩,data,rfl⟩
      split at data
      next zero =>
        obtain ⟨rfl,rfl⟩ := data
        subst n
        exact ⟨by simp [boundedList],rfl⟩
      next pos =>
        obtain ⟨s,_,_,⟨rfl,rfl⟩,ok,rfl⟩ := data
        obtain ⟨tail,rest,rfl⟩ := bind_pure.mp ok
        obtain ⟨⟨len,all⟩,rfl⟩ := ih _ _ |>.mp rest
        refine ⟨⟨Nat.succ_le_succ len,?_⟩,?_⟩
        · rw [List.forall_mem_cons]
          exact ⟨⟨Nat.pos_of_ne_zero pos,fit⟩,all⟩
        · simp [wire,item]
    · rintro ⟨⟨len,all⟩,rfl⟩
      cases ss with
      | nil =>
        exact ⟨_,_,_,u8_put (by decide : 0 < 256),pure_ok _,rfl⟩
      | cons s tail =>
        obtain ⟨⟨pos,fit⟩,valid⟩ := List.forall_mem_cons.mp all
        have recOk := (ih tail _).mpr ⟨⟨Nat.succ_le_succ_iff.mp len,valid⟩,rfl⟩
        refine ⟨_,_,s ++ wire tail,u8_put fit,?_,?_⟩
        · simp only [Nat.ne_of_gt pos,↓reduceIte]
          exact compose (put_bytes s) (bind_pure.mpr ⟨tail,recOk,rfl⟩)
        · simp [wire,item]

def Valid (ss : List Bytes) := boundedList Sized 255 ss ∧ (wire ss).length < 65536

def put (ss : List Bytes) := little 2 (wire ss).length ++ wire ss

def parser : ByteGrammar (List Bytes) := do
  let n ← le 2
  bounded n (grammar 255)

theorem canonical : Canonical parser Valid put := by
  intro ss xs
  rw [parser,bind_iff]
  constructor
  · rintro ⟨n,_,_,h,ok,rfl⟩
    obtain ⟨bound,rfl⟩ := leField_iff.mp h
    obtain ⟨rfl,sub⟩ := bounded_iff.mp ok
    obtain ⟨valid,rfl⟩ := (raw_iff 255 ..).mp sub
    exact ⟨⟨valid,bound⟩,rfl⟩
  · rintro ⟨⟨ok,fit⟩,rfl⟩
    exact ⟨_,_,_,put_le (w := 2) fit,bounded_iff.mpr ⟨rfl,(raw_iff 255 ..).mpr ⟨ok,rfl⟩⟩,rfl⟩

theorem limit {ss : List Bytes} (ok : Valid ss) :
    1 ≤ (ss ++ [[]]).length ∧ (ss ++ [[]]).length ≤ 256 ∧
    ∀ s ∈ ss ++ [[]], s.length ≤ 255 := by
  have := ok.1.1
  refine ⟨by simp,by simp;omega,?_⟩
  intro s mem
  rcases List.mem_append.mp mem with inL | inR
  · exact Nat.le_of_lt_succ (ok.1.2 _ inL).2
  · rw [List.mem_singleton.mp inR];decide

end RCompress.Shared.Affixes
