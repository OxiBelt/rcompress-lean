import RCompress.Core.PeakFront

namespace RCompress.SeriesCost
variable {α : Type}

/-- When crossing a budget w buys a byte saving in one row, the
    improved alternative must peak at the same g(w) in every row.
    Ties need no common threshold. -/
def Synchronized (price : α → Bill) (g : Nat → Nat) (rows : List (List α)) :=
  (∀ w, w ≤ g w) ∧
  ∀ row ∈ rows, ∀ a ∈ row, ∀ b ∈ row, ∀ w,
    (price a).peak ≤ w → w < (price b).peak → (price b).bytes < (price a).bytes →
      (price b).peak = g w

def snap (g : Nat → Nat) (w u : Nat) := if u < g w then w else g w

variable {price : α → Bill} {g : Nat → Nat} {rows : List (List α)}
  {w u : Nat} {xs ys : List α} {c : Bill}

theorem covers (sync : Synchronized price g rows)
    (first : Fits price w rows xs) (second : Fits price u rows ys) :
    ∃ zs, Fits price (snap g w u) rows zs ∧ (bill price zs).bytes ≤ (bill price ys).bytes := by
  obtain ⟨base,cap⟩ := first
  induction base generalizing ys with
  | nil =>
    cases second.1
    exact ⟨[],⟨.nil,Nat.zero_le _⟩,Nat.le_refl _⟩
  | @cons a xs row rows inside _ ih =>
    obtain ⟨law,head,tail⟩ : (∀ w, w ≤ g w) ∧ _ ∧ _ :=
      ⟨sync.1,List.forall_mem_cons.mp sync.2⟩
    obtain ⟨l,r⟩ := Nat.max_le.mp cap
    obtain ⟨used,limit⟩ := second
    cases used with
    | @cons b ys _ _ chosen good =>
      obtain ⟨x,y⟩ := Nat.max_le.mp limit
      obtain ⟨zs,⟨valid,low⟩,small⟩ := ih ⟨law,tail⟩ ⟨good,y⟩ r
      have room : w ≤ snap g w u := by unfold snap; split <;> have := law w <;> omega
      by_cases same : (price a).bytes ≤ (price b).bytes
      · exact ⟨a::zs,⟨.cons inside valid,Nat.max_le.mpr ⟨Nat.le_trans l room,low⟩⟩,
          Nat.add_le_add same small⟩
      have fit : (price b).peak ≤ snap g w u := by
        by_cases enough : (price b).peak ≤ w
        · exact Nat.le_trans enough room
        have eq := head _ inside _ chosen w l (by omega) (by omega)
        unfold snap
        split <;> omega
      exact ⟨b::zs,⟨.cons chosen valid,Nat.max_le.mpr ⟨fit,low⟩⟩,
        Nat.add_le_add (Nat.le_refl _) small⟩

def pair (price : α → Bill) (g : Nat → Nat) (rows : List (List α)) :=
  let w := floor price rows
  ([w,g w].filterMap fun k => (schedule price k rows).map (bill price)).eraseDups

theorem pair_bound (price : α → Bill) (g : Nat → Nat) (rows : List (List α)) :
    (pair price g rows).length ≤ 2 :=
  Nat.le_trans (no_more _) (List.length_filterMap_le ..)

theorem pair_iff (sync : Synchronized price g rows) :
    c ∈ pair price g rows ↔ Efficient price rows c := by
  unfold pair
  simp only [List.mem_eraseDups,List.mem_filterMap]
  constructor
  · rintro ⟨_,_,e⟩
    obtain ⟨xs,run,rfl⟩ := Option.map_eq_some_iff.mp e
    exact selected run
  · rintro ⟨⟨xs,valid,rfl⟩,optimal⟩
    let w := floor price rows
    let u := (bill price xs).peak
    obtain ⟨base,used,eq⟩ := witness price valid
    have one : Fits price w rows base := ⟨used,Nat.le_of_eq eq⟩
    have two : Fits price u rows xs := ⟨valid,Nat.le_refl _⟩
    obtain ⟨ys,fit,le⟩ := covers sync one two
    obtain ⟨zs,got⟩ := available fit
    obtain ⟨⟨yes,low⟩,best⟩ := best got
    have bound : snap g w u ≤ u := by
      have : w ≤ u := lower_global price valid
      unfold snap; split <;> omega
    have win := optimal _ ⟨zs,yes,rfl⟩
      ⟨Nat.le_trans (best ys fit).1 le,Nat.le_trans low bound⟩
    exact ⟨snap g w u,by change _ ∈ [w,g w]; unfold snap; split <;> simp,by rw [got,Option.map_some,win]⟩

theorem same (sync : Synchronized price g rows) :
    c ∈ pair price g rows ↔ c ∈ points price rows := by
  rw [pair_iff sync,points_iff]

end RCompress.SeriesCost
