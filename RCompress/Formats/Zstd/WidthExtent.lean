import RCompress.Formats.Zstd.WidthVisit

namespace RCompress.Zstd.Inspect.Width

/-- Fold the two wire size constraints into the same traversal as
    literal validation and sequence measurement. -/
def loop (s : Count) (peak : Nat) : List Block → Option (Count × Nat)
  | [] => some (s,peak)
  | b :: bs =>
    match one s.next s.count b with
    | none => none
    | some x => loop (add s x) (max peak (Projection.outer b)) bs

theorem loop_eq (s : Count) (peak : Nat) (bs : List Block) :
    loop s peak bs = (walk one 0 s bs).map (fun x => (x,max peak (Projection.width bs))) := by
  induction bs generalizing s peak with
  | nil => simp [loop,walk,Projection.width]
  | cons b bs ih =>
    rw [loop,walk,Nat.zero_add]
    cases one s.next s.count b with
    | none => rfl
    | some a => simp [ih,Projection.width,Nat.max_assoc]

def all (t : Tracks) (bs : List Block) := loop ⟨.zero,0,t⟩ 0 bs

theorem all_eq (t : Tracks) (bs : List Block) :
    all t bs = (scan t 0 bs).map (fun x => (x,Projection.width bs)) := by
  simp [all,loop_eq,scan,scanWith]

end RCompress.Zstd.Inspect.Width
