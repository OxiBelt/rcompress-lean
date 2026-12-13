import RCompress.Core.StageDrive

namespace RCompress.Wire.Script

variable {ι α : Type} {R : ι → Type} {n k : Nat} {s : Script R α}
  {t : Trial R α} {g : Grammar α}

def Trial.left (t : Trial R α) :=
  match t.event with
  | .pause _ rest => rest.length
  | _ => 0

theorem scanSaved (n : Nat) (s : Script R α) (bs : Bits) (a : Stats) :
    let t := scan n s bs a
    t.stats.saved = a.saved + t.left ∧ t.left ≤ bs.length ∧ t.left ≤ n-1 := by
  induction s generalizing bs a with
  | done | bad => exact ⟨rfl,Nat.zero_le _,Nat.zero_le _⟩
  | need g next ih =>
    rw [scan]
    cases hit : g.run bs with
    | none =>
      dsimp only;split
      next ok => exact ⟨rfl,Nat.le_refl _,by change bs.length ≤ n-1;omega⟩
      next => exact ⟨rfl,Nat.zero_le _,Nat.zero_le _⟩
    | some pair =>
      obtain ⟨x,r⟩ := pair
      obtain ⟨cost,sz,w⟩ := ih x r a.hit
      exact ⟨cost,Nat.le_trans sz (Grammar.consumed hit),w⟩

theorem Trial.posts (t : Trial R α) (n : Nat) (bs : Bits) :
    let u := t.add n bs
    u.stats.saved = t.stats.saved+u.left ∧ u.left ≤ t.left+bs.length ∧ u.left ≤ n-1 := by
  obtain ⟨event,a⟩ := t
  cases event with
  | invalid | finish => exact ⟨rfl,Nat.zero_le _,Nat.zero_le _⟩
  | pause s r =>
    have ok := scanSaved n s (r++bs) a
    rw [List.length_append] at ok
    exact ok

def fees (cap start : Nat) : List Bits → Nat
  | [] => 0
  | a::rest => min cap (start+a.length) + fees cap (start+a.length) rest

theorem Trial.accounts (t : Trial R α) (n total : Nat) (parts : List Bits) (lo : t.left ≤ total) :
    let u := parts.foldl (Trial.add n) t
    u.stats.saved ≤ t.stats.saved + fees (n-1) total parts ∧
      u.left ≤ total + parts.flatten.length := by
  induction parts generalizing total t with
  | nil => exact ⟨Nat.le_refl _,lo⟩
  | cons x xs ih =>
    obtain ⟨eq,sz,le⟩ := t.posts n x
    have low := Nat.le_trans sz (Nat.add_le_add_right lo x.length)
    obtain ⟨cost,bound⟩ := ih (t.add n x) (total+x.length) low
    rw [List.foldl_cons,List.flatten_cons,List.length_append,fees]
    dsimp only
    rw [eq] at cost;omega

def dry (s : Script R α) : Trial R α := ⟨.pause s [],{}⟩

theorem startAt (n : Nat) (s : Script R α) (xs : List Bits) (last : Bits) :
    drive n s (xs++[last]) = (xs.foldl (Trial.add n) (dry s)).add n last := by
  cases xs with
  | nil => rfl
  | cons a xs => simp only [drive,List.cons_append,List.foldl_append,List.foldl_cons,List.foldl_nil];rfl

theorem Models.price {xs : List Bits} {last : Bits} {x : α} {r : Bits}
    (ok : Models n k s g) (accepted : g.run (xs.flatten++last) = some (x,r)) :
    (Script.drive n s (xs++[last])).stats.saved ≤ fees (n-1) 0 xs := by
  have hit := ok.refines (xs++[last])
  simp only [List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,accepted] at hit
  rw [startAt] at hit ⊢
  let before := xs.foldl (Trial.add n) (dry s)
  have empty : (before.add n last).left = 0 := by
    change (before.add n last).result = some (x,r) at hit
    rw [Trial.result] at hit;rw [Trial.left]
    cases eq : (before.add n last).event <;> rw [eq] at hit <;> first | rfl | contradiction
  have spent := ((dry s).accounts n 0 xs (Nat.le_refl _)).1
  change before.stats.saved ≤ 0 + _ at spent
  rw [Nat.zero_add] at spent
  rw [(before.posts n last).1,empty,Nat.add_zero]
  exact spent

end RCompress.Wire.Script
