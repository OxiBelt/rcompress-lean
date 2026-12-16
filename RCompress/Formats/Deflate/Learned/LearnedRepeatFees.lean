import RCompress.Formats.Deflate.Learned.LearnedPolicy

namespace RCompress.Deflate.Learned.Census
open LZ Wave Wave.Joint

abbrev Field := Sum UInt8 (Nat × Nat)

def field : Token → Field
  | .lit u => .inl u
  | .copy d n => .inr (n,symbol d)

def amount (b : Model) : Field → Nat
  | .inl u => PrefixCode.width b.books.literals u.toNat
  | .inr (n,j) => Quote.combine (Quote.lengthPrice b n) (Quote.distancePrice b j)

theorem exact_amount (b : Model) (layout : Quote.Layout) {t : Token}
    (ok : permitted fixedLL fixedD (some t)) :
    amount b (field t) = Quote.reader b layout t := by
  rw [Quote.prices b layout ok]
  cases t with
  | lit u => exact (Quote.literal b u).symm
  | copy d n =>
    obtain ⟨lo,hi,pos,cap,_⟩ := ok
    exact (Quote.copy b pos cap lo hi).symm

theorem one_lookup (b : Model) (layout : Quote.Layout) {t u : Token}
    (one : permitted fixedLL fixedD (some t)) (two : permitted fixedLL fixedD (some u))
    (alias : field t = field u) :
    Quote.reader b layout t = Quote.reader b layout u := by
  rw [← exact_amount b layout one,alias,exact_amount b layout two]

def groups : List Token → List Field
  | [] => []
  | t::ts =>
    let tail := groups ts
    if field t ∈ tail then tail else field t :: tail

theorem group_iff {ts : List Token} {k : Field} :
    k ∈ groups ts ↔ ∃ t ∈ ts, field t = k := by
  induction ts with
  | nil => simp [groups]
  | cons x xs ih =>
    rw [groups]
    have step : (∃ t ∈ x::xs, field t = k) ↔ k = field x ∨ k ∈ groups xs := by
      rw [ih]
      simp [eq_comm]
    rw [step]
    split
    next hit => exact (or_iff_right_of_imp (fun eq => eq ▸ hit)).symm
    next => exact List.mem_cons

theorem compact (ts : List Token) :
    (groups ts).Nodup ∧ (groups ts).length ≤ ts.length := by
  induction ts with
  | nil => exact ⟨List.nodup_nil,Nat.le_refl _⟩
  | cons x xs ih =>
    rw [groups,List.length_cons]
    split
    · exact ⟨ih.1,Nat.le_succ_of_le ih.2⟩
    next fresh => exact ⟨List.nodup_cons.mpr ⟨fresh,ih.1⟩,Nat.succ_le_succ ih.2⟩

theorem thirty {ts : List Token} {n : Nat} (long : 3 ≤ n) (same : ∀ t ∈ ts, t.size = n)
    (ok : ∀ t ∈ ts, permitted fixedLL fixedD (some t)) : (groups ts).length ≤ 30 := by
  let codes : List Field := (List.range 30).map fun j => .inr (n,j)
  have sub : groups ts ⊆ codes := by
    intro f hit
    obtain ⟨u,seen,rfl⟩ := group_iff.mp hit
    have len := same _ seen
    cases u with
    | lit x => change 1 = n at len;omega
    | copy d m =>
      change m = n at len
      subst m
      obtain ⟨_,_,pos,lim,_⟩ := ok _ seen
      exact List.mem_map.mpr ⟨symbol d,List.mem_range.mpr (distance_range pos lim),rfl⟩
  have bound := (compact ts).1.length_le_of_subset sub
  simpa [codes] using bound

end RCompress.Deflate.Learned.Census
