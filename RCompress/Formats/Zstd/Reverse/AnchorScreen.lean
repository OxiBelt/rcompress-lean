import RCompress.Formats.Zstd.Reverse.AnchorPlanning
import RCompress.Formats.Zstd.Reverse.AfterSelection

namespace RCompress.Zstd.Backward.Anchor.Screen
open LZ Wave Wave.Joint RCompress.Zstd.Joined Post

def lo (r : Joined.Request) (ts : List Token) : Price :=
  (floorPrice initial ts,Post.cost r ts)

def hi (r : Joined.Request) := (Post.keep r).map (Post.fee r)

def candidates (r : Joined.Request) :=
  let upper := hi r
  (Post.paths r).filter fun ts =>
    let floor := lo r ts
    upper.all fun p => decide (Under p floor → p = floor)

variable {r : Joined.Request} {ts : List Token} {p : Price}

theorem membership : ts ∈ candidates r ↔
    ts ∈ Post.paths r ∧ ∀ p ∈ hi r, Under p (lo r ts) → p = lo r ts := by
  simp only [candidates,List.mem_filter,List.all_eq_true,decide_eq_true_eq]

theorem feasible (wide : 0 < r.width) (small : r.source.length ≤ 131072)
    (hit : p ∈ hi r) : Stored.Physical r p := by
  obtain ⟨xs,seen,rfl⟩ := List.mem_map.mp hit
  have path : xs ∈ Post.paths r := (List.mem_filter.mp seen).1
  have legal := (Post.membership.mp path).1
  exact ⟨_,legal,(Stored.stored legal small).symm,Post.minimum wide path⟩

theorem bound (wide : 0 < r.width) (small : r.source.length ≤ 131072)
    (legal : Expands Group.limits [] ts r.source) {vs : List Nat} {t : Repeats}
    (ok : Realizes initial (asks 0 ts) vs t) (len : (Search.serialize ts vs).length = p.1)
    (sched : Scheduled r ts p.2) : ts ∈ Post.paths r ∧ Under (lo r ts) p := by
  have ⟨hit,le⟩ := Post.lower wide legal sched
  exact ⟨hit,Nat.le_trans (floor_le legal small ok) (Nat.le_of_eq len),le⟩

theorem safe (wide : 0 < r.width) (small : r.source.length ≤ 131072)
    (legal : Expands Group.limits [] ts r.source) {vs : List Nat} {t : Repeats}
    (ok : Realizes initial (asks 0 ts) vs t) (len : (Search.serialize ts vs).length = p.1)
    (sched : Scheduled r ts p.2)
    (best : Project.Minimal (Search.Physical (Search.Wire.fresh r) r.work.domain) p) :
    ts ∈ candidates r := by
  have ⟨member,price⟩ := bound wide small legal ok len sched
  apply membership.mpr
  refine ⟨member,?_⟩
  intro q hit le
  have eq := best.2 q (Search.Compare.physical (feasible wide small hit) initial) (le.trans price)
  exact le.eq (eq.symm ▸ price)

theorem earlier (wide : 0 < r.width) (small : r.source.length ≤ 131072)
    (hit : ts ∈ Post.keep r) : ts ∈ candidates r := by
  obtain ⟨legal,n,plan,best⟩ := (Post.retained wide small).mp hit
  have ⟨member,price⟩ := bound (p := ((Stored.body ts).length,n)) wide small legal
    (Search.Compare.spell legal initial 0) (congrArg List.length (Search.Compare.stored ts)) plan
  refine membership.mpr ⟨member,?_⟩
  intro q seen le
  have eq := best.2 _ (feasible wide small seen) (le.trans price)
  exact le.eq (eq.symm ▸ price)

theorem rejected (wide : 0 < r.width) (small : r.source.length ≤ 131072)
    (ok : ts ∈ Post.paths r) (out : ts ∉ candidates r) :
    ∃ xs ∈ candidates r, Under (Post.fee r xs) (lo r ts) ∧ Post.fee r xs ≠ lo r ts := by
  rw [membership] at out
  have h := Classical.not_forall.mp (show ¬∀ p ∈ hi r, Under p (lo r ts) → p = lo r ts
    from fun all => out ⟨ok,all⟩)
  obtain ⟨p,bad⟩ := h
  have seen : p ∈ hi r := Classical.byContradiction (fun no => bad (fun h => False.elim (no h)))
  obtain ⟨xs,kept,rfl⟩ := List.mem_map.mp seen
  refine ⟨xs,earlier wide small kept,?_,?_⟩
  · exact Classical.byContradiction (fun no => bad (fun _ h => False.elim (no h)))
  · intro eq
    exact bad (fun _ _ => eq)

end RCompress.Zstd.Backward.Anchor.Screen
