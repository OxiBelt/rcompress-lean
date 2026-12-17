import RCompress.Formats.Zlib.Preset.AgreementMerge

namespace RCompress.Zlib.Preset
open Wire LZ

namespace Signature

/-- Independent all-pairs requirement at the requested threshold. -/
def Consensus (t : Nat) (ds : List Bytes) :=
  ∀ d ∈ ds, ∀ e ∈ ds, t ≤ tag d e

theorem star {t : Nat} {ds : List Bytes} {d : Bytes} (present : d ∈ ds) :
    Consensus t ds ↔ ∀ e ∈ ds, t ≤ tag d e := by
  constructor
  · intro all;exact all d present
  · intro ok x hx y hy
    have left := ok x hx
    rw [reverse] at left
    exact Nat.le_trans (Nat.le_min.mpr ⟨left,ok y hy⟩) (triangle ..)

namespace Group

def Exact (a : Group) (xs : List Bytes) :=
  a.representative ∈ xs ∧ ∀ t, t ≤ a.code ↔ Consensus t xs

theorem atom (x : Bytes) : (single x).Exact [x] := by
  refine ⟨List.mem_cons_self,?_⟩
  intro t
  rw [star (d := x) List.mem_cons_self]
  simp [single,identical]

theorem combine {a b : Group} {xs ys : List Bytes} (x : a.Exact xs) (y : b.Exact ys) :
    (a.merge b).Exact (xs++ys) := by
  refine ⟨List.mem_append_left _ x.1,?_⟩
  intro t
  rw [agreement,x.2,y.2]
  constructor
  · rintro ⟨left,right,bridge⟩
    apply (star (List.mem_append_left ys x.1)).mpr
    intro d hit
    rcases List.mem_append.mp hit with l|r
    · exact left _ x.1 d l
    · exact Nat.le_trans (Nat.le_min.mpr ⟨bridge,right _ y.1 d r⟩) (triangle ..)
  · intro all
    exact ⟨fun _ h _ j => all _ (List.mem_append_left _ h) _ (List.mem_append_left _ j),
      fun _ h _ j => all _ (List.mem_append_right _ h) _ (List.mem_append_right _ j),
      all _ (List.mem_append_left _ x.1) _ (List.mem_append_right _ y.1)⟩

def scan (x : Bytes) (xs : List Bytes) := xs.foldl (fun a d => a.merge (single d)) (single x)

theorem fold {a : Group} {xs : List Bytes} (c : a.Exact xs) (ys : List Bytes) :
    (ys.foldl (fun p d => p.merge (single d)) a).Exact (xs++ys) := by
  induction ys generalizing a xs with
  | nil => simpa
  | cons d ds ih =>
    simpa using ih (combine c (atom d))

theorem scanExact (x : Bytes) (xs : List Bytes) : (scan x xs).Exact (x::xs) :=
  fold (atom x) xs

theorem reflects (x : Bytes) (xs : List Bytes) {q : Query} (ok : q.Valid) :
    q.demand ≤ (scan x xs).code ↔
      ∀ d ∈ x::xs, ∀ e ∈ x::xs, q.Agrees d e := by
  rw [(scanExact x xs).2,Consensus]
  simp only [test ok]

end Group

end Signature

end RCompress.Zlib.Preset
