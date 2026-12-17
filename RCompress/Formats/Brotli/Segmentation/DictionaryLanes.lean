import RCompress.Formats.Brotli.Segmentation.ScalarAgreement
import RCompress.Formats.Brotli.Sources

namespace RCompress.Brotli.Segment

namespace Lane

abbrev Engine := Rewrite → Bool → Bytes → Bytes
def Correct (impl : Engine) := ∀ op mode xs, impl op mode xs = applyUnits op mode xs

theorem baseline : Correct applyUnits := fun _ _ _ => rfl
theorem network : Correct dispatch := equivalent
theorem allLanes : Correct vector := exact

def choose (a b : Engine) (test : Rewrite → Bool → Bytes → Bool) : Engine :=
  fun op mode xs => if test op mode xs then a op mode xs else b op mode xs

theorem selectable {a b : Engine} (ha : Correct a) (hb : Correct b)
    (test : Rewrite → Bool → Bytes → Bool) : Correct (choose a b test) := by
  intro op mode xs
  simp [choose,ha op mode xs,hb op mode xs]

def act (impl : Engine) (op : Action) (xs : Bytes) :=
  match op with
  | .first f => impl f false xs
  | .all f => impl f true xs
  | a => a.run xs

def word (impl : Engine) (t : Transform) (xs : Bytes) :=
  t.lead ++ act impl t.op xs ++ t.trail

def extract (impl : Engine) (d : Dictionary) (n code : Nat) : Option Bytes := do
  let count := population d.words.depths n
  if count = 0 then none else
    let t ← d.transforms[code/count]?
    return word impl t (d.words.fetch n (code%count))

def search (impl : Engine) (n : Nat) : List Dictionary → Nat → Option Bytes
  | [],_ => none
  | d::ds,code =>
    if code < d.capacity n then extract impl d n code
    else search impl n ds (code-d.capacity n)

variable {impl : Engine}

theorem wordEq (ok : Correct impl) (t : Transform) (xs : Bytes) :
    word impl t xs = t.run xs := by
  rw [word,Transform.run]
  cases t.op <;> simp [act,Action.run,ok _ _ _]

theorem extractEq (ok : Correct impl) (d : Dictionary) (n code : Nat) :
    extract impl d n code = d.get n code := by
  simp only [extract,Dictionary.get,wordEq ok]

theorem searchEq (ok : Correct impl) (n : Nat) (ds : List Dictionary) (code : Nat) :
    search impl n ds code = lookup n ds code := by
  induction ds generalizing code with
  | nil => rfl
  | cons d ds ih => rw [search,lookup,extractEq ok,ih]

theorem member (ok : Correct impl) (n : Nat) (ds : List Dictionary) (code : Nat)
    (out : Bytes) : search impl n ds code = some out ↔ Static n ds code out := by
  rw [searchEq ok,lookup_iff]

end Lane

end RCompress.Brotli.Segment
