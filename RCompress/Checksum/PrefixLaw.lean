import RCompress.Algorithms.Periodic

namespace RCompress.LZ

/-- State transitions for a literal and for any positive-length portion
    of a copy. The copy arguments refer to prefixes before the source,
    at the current position, and at the end of the residual source. -/
structure Updates (α : Type) where
  literal : α → UInt8 → α
  copy : Nat → Nat → α → α → α → α

structure Preserves {α : Type} (u : Updates α) (meaning : Bytes → α) : Prop where
  literal : ∀ h x, u.literal (meaning h) x = meaning (h++[x])
  copy : ∀ h xs n, 0 < xs.length →
    u.copy xs.length n (meaning h) (meaning (h++xs)) (meaning (h++xs.take (n%xs.length))) =
      meaning (h++xs++periodic (h++xs) xs.length n)

structure Query where
  base : Nat
  token : Token
  count : Nat
  deriving Repr,BEq,Inhabited

def Query.sources (q : Query) : List Nat :=
  match q.token with
  | .lit _ => [q.base]
  | .copy d _ => [q.base-d,q.base,q.base-d+q.count%d]

def Query.read {α : Type} (q : Query) (u : Updates α) (fetch : Nat → α) : α :=
  match q.token with
  | .lit b => u.literal (fetch q.base) b
  | .copy d _ => u.copy d q.count (fetch (q.base-d)) (fetch q.base)
      (fetch (q.base-d+q.count%d))

variable {α : Type} {u : Updates α} {meaning : Bytes → α}
    {h out : Bytes} {p : Limits} {d i n j : Nat} {t : Token}

theorem Copy.first (ok : Copy h d out) (fit : n ≤ out.length) :
    out.take n = periodic h d n := by
  have eq := ok.unique.trans (periodic_eq_scalar (n := out.length) ok.1 ok.2.1).symm
  conv => lhs;rw [eq,periodic,← List.map_take,List.take_range,Nat.min_eq_left fit]
  rfl

theorem Step.source (ok : Step p h t out) (mem : j ∈ (Query.mk h.length t n).sources) :
    j ≤ h.length := by
  cases t with
  | lit b => simp only [Query.sources,List.mem_singleton] at mem;omega
  | copy d m =>
    have lo := ok.2.2.1
    have hi := ok.2.2.2.1
    have := Nat.mod_lt n lo
    simp only [Query.sources,List.mem_cons,List.not_mem_nil,or_false] at mem;omega

theorem Preserves.interval (law : Preserves u meaning) (ok : Copy h d out)
    (fit : n ≤ out.length) :
    u.copy d n (meaning (h.take (h.length-d))) (meaning h)
      (meaning (h.take (h.length-d+n%d))) = meaning (h++out.take n) := by
  let left := h.take (h.length-d)
  let seed := h.drop (h.length-d)
  have bound : d ≤ h.length := ok.2.1
  have len : seed.length = d := by rw [show seed = h.drop (h.length-d) from rfl,List.length_drop];omega
  have all : left++seed = h := List.take_append_drop ..
  rw [ok.first fit,List.take_add]
  have e := law.copy left seed n (by rw [len];exact ok.1)
  rw [len,all] at e
  exact e

theorem Preserves.query (law : Preserves u meaning) (ok : Step p h t out)
    (pos : 0 < n) (fit : n ≤ t.size) (fetch : Nat → α)
    (saved : ∀ i ∈ (Query.mk h.length t n).sources, fetch i = meaning (h.take i)) :
    (Query.mk h.length t n).read u fetch = meaning (h++out.take n) := by
  cases t with
  | lit b =>
    have eq : n = 1 := by change n ≤ 1 at fit;omega
    have ex : out = [b] := ok
    rw [Query.read,saved _ (by simp [Query.sources]),List.take_length,eq,ex]
    exact law.literal ..
  | copy d m =>
    have len : n ≤ out.length := by rw [ok.size];exact fit
    simp only [Query.sources,List.mem_cons,List.not_mem_nil,or_false] at saved
    simp only [Query.read]
    rw [saved _ (.inl rfl),saved _ (.inr (.inl rfl)),saved _ (.inr (.inr rfl)),
      List.take_length]
    exact law.interval ok.2.2 len

end RCompress.LZ
