import RCompress.Formats.Zstd.History

namespace RCompress.Zstd.Context
open LZ

/-- The byte count required by a sequence continuation, with the
    written position kept independently of the bytes. -/
def reach (c : Context) (n : Nat) :=
  match c.rule with
  | .inclusive => c.window
  | .rfc => if n ≤ c.window ∧ c.dictionary ≠ [] then c.window else c.window-1

def View (c : Context) (a b : Bytes) :=
  a.length = b.length ∧ retain (c.reach a.length) a = retain (c.reach b.length) b

variable {c : Context} {a b : Bytes} {n m d : Nat}

theorem reach_bound (c : Context) (n : Nat) : c.reach n ≤ c.window := by
  rw [reach]
  cases c.rule
  · dsimp only;split <;> omega
  · exact Nat.le_refl _

theorem monotone (c : Context) (le : n ≤ m) : c.reach m ≤ c.reach n := by
  unfold reach
  cases c.rule
  · dsimp only
    split
    next openDict => rw [ite_eq_left ⟨Nat.le_trans le openDict.1,openDict.2⟩];exact Nat.le_refl _
    next => split <;> omega
  · exact Nat.le_refl _

theorem accessible (allowed : c.allowed n d) (fit : d ≤ c.dictionary.length+n) :
    min d n ≤ c.reach n := by
  have nz : n < d → c.dictionary ≠ [] := by
    intro hi empty;rw [empty,List.length_nil] at fit;omega
  unfold Context.allowed at allowed
  unfold reach
  cases rule : c.rule <;> rw [rule] at allowed
  · dsimp only at allowed ⊢
    split at allowed
    · split <;> omega
    next farther =>
      rw [ite_eq_left ⟨allowed,nz (by omega)⟩]
      omega
  · dsimp only at allowed ⊢
    split at allowed <;> omega

theorem shrink {small large : Nat} (le : small ≤ large) (h : Bytes) :
    retain small (retain large h) = retain small h := by
  unfold retain
  rw [List.drop_drop,List.length_drop];congr 1;omega

theorem View.append (same : c.View a b) (xs : Bytes) : c.View (a++xs) (b++xs) := by
  obtain ⟨len,e⟩ := same
  rw [len] at e
  rw [View,List.length_append,List.length_append,len]
  have enough := monotone c (Nat.le_add_right b.length xs.length)
  have eq := congrArg (retain (c.reach (b.length+xs.length))) e
  rw [shrink enough,shrink enough] at eq
  exact ⟨rfl,by rw [← retain_append,eq,retain_append]⟩

theorem View.copy (same : c.View a b) (access : c.allowed a.length d)
    {xs : Bytes} (ok : Copy (c.dictionary ++ a) d xs) : Copy (c.dictionary ++ b) d xs := by
  have fit := ok.2.1
  rw [List.length_append] at fit
  obtain ⟨len,e⟩ := same
  rw [← len] at e
  by_cases short : a.length ≤ c.reach a.length
  · have eq : a = b := by
      unfold retain at e
      simpa [← len,Nat.sub_eq_zero_of_le short] using e
    rwa [← eq]
  have small : d ≤ c.reach a.length := by have := accessible access fit;omega
  rw [← copy_retain small,retain_front (by omega : c.reach a.length ≤ b.length),← e,
    ← retain_front (by omega : c.reach a.length ≤ a.length) c.dictionary,copy_retain small]
  exact ok

theorem View.symm (same : c.View a b) : c.View b a := ⟨same.1.symm,same.2.symm⟩

theorem View.transfer (same : c.View a b) {r t : Repeats} {pool out : Bytes}
    {qs : List Sequence} (run : Executes c r a pool qs out t) :
    Executes c r b pool qs out t := by
  induction run generalizing b with
  | last => exact .last ..
  | @next r h lits pool q qs frag tail s t size count transition allowed len copy _ ih =>
    have prev : c.allowed (h ++ lits).length s.first := by
      rw [List.length_append,count];exact allowed
    rw [same.1] at allowed
    rw [List.append_assoc] at copy
    have ext := same.append lits
    exact .next size count transition allowed len
      (by rw [List.append_assoc];exact ext.copy prev copy) (ih (ext.append frag))

theorem View.part (same : c.View a b) {s t : Tracks} {blk : Block} {out : Bytes}
    (run : Part c s a blk out t) : Part c s b blk out t := by
  cases run with
  | raw valid cap => exact .raw valid cap
  | coded x y lit codes replay cap => exact .coded x y lit codes (same.transfer replay) cap

end RCompress.Zstd.Context
