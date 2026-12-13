import RCompress.Checksum.PrefixLaw

namespace RCompress.LZ

structure Restore (α : Type) where
  width : Nat
  apply : Nat → Nat → α → α → α

variable {α : Type} {f : Bytes → α} {mode : Restore α} {op : Updates α}

def Restore.Valid (m : Restore α) (meaning : Bytes → α) :=
  ∀ h xs : Bytes, ∀ r, 0 < r → r < xs.length → xs.length ≤ m.width →
    m.apply xs.length r (meaning h) (meaning (h++xs)) = meaning (h++xs.take r)

def noRestore (a : α) : Restore α := ⟨0,fun _ _ _ _ => a⟩

theorem noRestore_ok (a : α) (meaning : Bytes → α) : (noRestore a).Valid meaning :=
  fun _ xs _ _ _ cap => by change xs.length ≤ 0 at cap;omega

def Query.needs (q : Query) (cap : Nat) :=
  match q.token with
  | .lit _ => [q.base]
  | .copy d _ =>
    if q.count%d = 0 ∨ d ≤ cap then [q.base-d,q.base]
    else [q.base-d,q.base,q.base-d+q.count%d]

def Query.evaluate (q : Query) (ops : Updates α) (m : Restore α) (get : Nat → α) :=
  match q.token with
  | .lit b => ops.literal (get q.base) b
  | .copy d _ =>
    let p := get (q.base-d)
    let s := get q.base
    let r := q.count%d
    let y := if r = 0 then p
      else if d ≤ m.width then m.apply d r p s
      else get (q.base-d+r)
    ops.copy d q.count p s y

theorem Query.sub (q : Query) (cap : Nat) : q.needs cap ⊆ q.sources := by
  unfold needs sources
  cases q.token
  · exact fun _ h => h
  · simp;split <;> simp

theorem Query.price (q : Query) (cap : Nat) :
    (q.needs cap).length ≤ 3 := by
  unfold needs
  cases q.token
  · simp
  · simp;split <;> simp

theorem Query.monotone (q : Query) {a b : Nat} (le : a ≤ b) :
    q.needs b ⊆ q.needs a := by
  unfold needs
  cases q.token
  · exact fun _ h => h
  · simp;split <;> split <;> first | omega | simp

theorem Restore.interval (ok : mode.Valid f) {h : Bytes} {d r : Nat} (fit : d ≤ h.length)
    (small : d ≤ mode.width) (pos : 0 < r) (lt : r < d) :
    mode.apply d r (f (h.take (h.length-d))) (f h) = f (h.take (h.length-d+r)) := by
  let xs := h.drop (h.length-d)
  have len : xs.length = d := by unfold xs;rw [List.length_drop];omega
  have eq := ok (h.take (h.length-d)) xs r pos (by rwa [len]) (by rwa [len])
  rw [len,show h.take (h.length-d) ++ xs = h from List.take_append_drop ..] at eq
  rw [List.take_add];exact eq

end RCompress.LZ
