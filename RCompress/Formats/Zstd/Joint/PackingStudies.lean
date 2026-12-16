import RCompress.Formats.Zstd.Joint.KeyFrontier
import RCompress.Formats.Zstd.Joint.ResidualFilter

namespace RCompress.Zstd.Joined.Stored.Compact.Layout
open LZ Wave Joint Octets

def keys (width : Nat) (xs : Array Position) := xs.map (Layout.encode width)

def find (width : Nat) (ps : List Plane) (xs : Array Position) (q : Position) :=
  Plane.select (columns (keys width xs)) (Octets.split (Layout.encode width q)) ps
    (List.range xs.size)

def correct (u : Bool) (i : Nat) (x : Position) := x.prior = i ∧ Possible u x

variable {u : Bool} {i width : Nat} {q : Position} {xs : Array Position} {ps : List Plane}

theorem scan (pos : 0 < width) (fits : width ≤ 134) (full : Plane.Complete ps)
    (valid : ∀ x ∈ xs, correct u i x) (query : correct u i q) :
    find width ps xs q = (List.range xs.size).filter (fun j => decide (xs[j]? = some q)) := by
  rw [find,Plane.scalar full]
  apply List.filter_congr
  intro j _
  rw [keys,Array.getElem?_map]
  cases hit : xs[j]? with
  | none => rfl
  | some x =>
    have live := valid x (Array.mem_of_getElem? hit)
    apply Bool.eq_iff_iff.mpr
    simp only [Option.map_some,beq_iff_eq,Option.some.injEq,decide_eq_true_eq]
    exact compare pos fits live.2 query.2 (live.1.trans query.1.symm)

theorem eligible {a : Graph} {w cap : Nat} {x : Entry}
    (limits : a.limits = Group.limits) (within : i ≤ a.input.size) (bounded : a.input.size ≤ 131072)
    (live : Viable (tariff u a.input.size).tariff a w cap i x) :
    correct u i x.code.state := by
  rw [(aligned limits within live).1]
  have src := Graph.legal_route live.1
  rw [limits,Parse] at src
  exact ⟨rfl,legal u src (by rw [remaining_length];omega)⟩

theorem storage (width : Nat) (xs : Array Position) :
    (rows (keys width xs)).size = 5*xs.size ∧
    (columns (keys width xs)).size = 5*xs.size := by
  simpa only [keys,Array.size_map] using footprint (keys width xs)

end RCompress.Zstd.Joined.Stored.Compact.Layout
