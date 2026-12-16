import RCompress.Formats.Zstd.Reverse.AnchorScreen

namespace RCompress.Zstd.Backward.Anchor.Screen
open LZ Wave Wave.Joint RCompress.Zstd.Joined

def price (r : Joined.Request) (ts : List Token) : Price :=
  (Floor.measure ts (choose initial ts).1,Post.cost r ts)

def winners (r : Joined.Request) := Project.prune (price r) (candidates r)

variable {r : Joined.Request} {ts : List Token} {p : Price}

theorem admits (wide : 0 < r.width) (small : r.source.length ≤ 131072)
    (ok : ts ∈ candidates r) :
    Search.Physical (Search.Wire.fresh r) r.work.domain (price r ts) := by
  have path := (membership.mp ok).1
  have legal := (Post.membership.mp path).1
  have real := Anchor.sound initial legal small
  exact ⟨ts,legal,_,_,real,(Floor.measured legal real small).symm,Post.minimum wide path⟩

theorem ceiling (small : r.source.length ≤ 131072) (ok : ts ∈ candidates r) :
    Under (price r ts) (Post.fee r ts) := by
  have legal := (Post.membership.mp (membership.mp ok).1).1
  have real := Anchor.sound initial legal small
  refine ⟨?_,Nat.le_refl _⟩
  rw [price,Post.fee,Floor.measured legal real small,Stored.stored legal small]
  exact (interval legal real small).2

theorem covers (wide : 0 < r.width) (small : r.source.length ≤ 131072) (p : Price)
    (ok : Search.Physical (Search.Wire.fresh r) r.work.domain p) :
    ∃ xs ∈ candidates r, Under (price r xs) p := by
  obtain ⟨ts,legal,_,_,real,len,tasks⟩ := ok
  have ⟨hit,low⟩ := bound (p := p) wide small legal real len tasks
  by_cases kept : ts ∈ candidates r
  · have ⟨ready,tight⟩ := plan (r := initial) legal small real
    refine ⟨ts,kept,?_,low.2⟩
    change Floor.measure ts (choose initial ts).1 ≤ _
    rw [Floor.measured legal ready small]
    exact Nat.le_trans tight (Nat.le_of_eq len)
  · obtain ⟨xs,inside,le,_⟩ := rejected wide small hit kept
    exact ⟨xs,inside,(ceiling small inside).trans (le.trans low)⟩

theorem result (wide : 0 < r.width) (small : r.source.length ≤ 131072) :
    p ∈ (winners r).map (price r) ↔
      Project.Minimal (Search.Physical (Search.Wire.fresh r) r.work.domain) p :=
  Project.exact _ (fun _ h => admits wide small h) (covers wide small)

theorem equal (s : Search.Solver) (wide : 0 < r.width) (small : r.source.length ≤ 131072)
    (deep : r.work.Full) :
    p ∈ (winners r).map (price r) ↔ p ∈ (s.solve (Search.Wire.fresh r)).map Search.view := by
  rw [result wide small,s.exact wide small deep,Search.Product.exact]
  rfl

theorem count (r : Joined.Request) :
    (winners r).length ≤ (LZ.enumerate Group.limits [] r.source).length :=
  Nat.le_trans (Preference.length ..) (Nat.le_trans (List.length_filter_le ..)
    (List.length_filter_le ..))

end RCompress.Zstd.Backward.Anchor.Screen
