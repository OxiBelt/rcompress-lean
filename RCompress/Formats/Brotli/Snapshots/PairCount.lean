import RCompress.Formats.Brotli.Snapshots.DisjointTails

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

/-- Cardinality defined independently of the dynamic program. -/
def mass (n : Nat) (q : State) := (language n q).length

theorem start (q : State) : mass 0 q = 1 := rfl

theorem advance (n : Nat) (q : State) :
    mass (n+1) q = ((edges n q).map (mass n)).sum := by
  simp only [mass,language,List.length_flatMap,List.length_map]
  rfl

theorem positive (n : Nat) (q : State) : 0 < mass n q := by
  have reached : Possible n q (observe q (List.replicate n 0)) :=
    ⟨_,List.length_replicate,rfl⟩
  exact List.length_pos_of_mem ((mem_iff ..).mpr reached)

def restrict (n : Nat) (p : Pair) := (p.1.take n,p.2.take n)

theorem trim (q : State) (xs ys : Bytes) :
    restrict xs.length (observe q (xs++ys)) = observe q xs := by
  simp [restrict,observe,splitAt]

theorem monotone (q : State) {n m : Nat} (le : n ≤ m) : mass n q ≤ mass m q := by
  have sub : language n q ⊆ (language m q).map (restrict n) := by
    intro p hp
    obtain ⟨xs,len,rfl⟩ := (mem_iff ..).mp hp
    let ys : Bytes := List.replicate (m-n) 0
    have total : (xs++ys).length = m := by simp [ys,len];omega
    exact List.mem_map.mpr ⟨observe q (xs++ys),
      (mem_iff ..).mpr ⟨_,total,rfl⟩,by rw [←len,trim]⟩
  have bound := (distinct n q).length_le_of_subset sub
  rwa [List.length_map] at bound

theorem oneStep (q : State) : mass 1 q = 1 := by
  simp [advance,edges,child,clip,Joint.alphabet]
  rfl

end RCompress.Brotli.Snapshots
