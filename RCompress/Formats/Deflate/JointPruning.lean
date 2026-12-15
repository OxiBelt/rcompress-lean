import RCompress.Formats.Deflate.JointVectors

namespace RCompress.Deflate.JointFixed
open LZ LZ.Wave Joint Direct

def byLength (n : Nat) : Token → Bool
  | .lit _ => false
  | .copy _ m => decide (n = m)

def rank : Token → Nat
  | .lit _ => 0
  | .copy d _ => distance d

def slot (w : Nat) : Token → Nat
  | .lit _ => 0
  | .copy d _ => min w d

def keep (r : Request) (i n : Nat) := (r.exact.edges i).filter (byLength n)

variable {r : Request} {i n : Nat} {t u : Token} {d e : Nat}

theorem range (pos : 0 < d) (hi : d ≤ 32768) : distance d < 14 := by
  obtain ⟨b,found,_⟩ := Wire.Band.locate distances_valid pos (by omega)
  have ok : offsets.all (fun b => decide (b.width < 14)) := by decide +kernel
  rw [distance,Wire.Band.selected_at found]
  exact of_decide_eq_true (List.all_eq_true.mp ok _ (List.mem_of_getElem? found))

theorem member (hit : t ∈ keep r i n) :
    ∃ d, t = .copy d n ∧ 0 < d ∧ d ≤ r.work.cap ∧ d ≤ 32768 ∧ 0 < n := by
  have ⟨mem,len⟩ := List.mem_filter.mp hit
  cases t with
  | lit => contradiction
  | copy d k =>
    have eq : n = k := of_decide_eq_true len
    subst k
    have ⟨legal,room⟩ := r.exact.allowed _ _ mem
    have edge := edge_copy.mp legal.1
    have bound : d ≤ r.work.cap := of_decide_eq_true room
    have cap : r.work.cap ≤ 32768 := Nat.min_le_left ..
    exact ⟨_,rfl,edge.2.1,bound,Nat.le_trans bound cap,edge.1.2.1⟩

theorem distinct (r : Request) (i n : Nat) :
    (keep r i n).Pairwise ((Test.flat fixedPrice 10).order r.width r.work.cap).apart := by
  have h := (((Test.flat fixedPrice 10).order r.width r.work.cap).basic
    (admitted r.work.restricted r.work.cap i)).separate
  exact h.filter _

end RCompress.Deflate.JointFixed

namespace RCompress.Deflate.JointFixed
open LZ LZ.Wave Joint Direct

variable {r : Request} {i n d e : Nat}

theorem replaces (wide : 0 < r.width) (one : 0 < d) (two : 0 < e) (live : 0 < n)
    (code : distance d ≤ distance e) (reach : Reaches r.width r.work.cap n d e) :
    Test.Related coding r.width r.work.cap (.copy d n) (.copy e n) :=
  .inr ⟨wide,⟨one,live⟩,⟨two,live⟩,rfl,(Joint.additive _ _).mpr (consistent _ _ _ code),
    fun _ ok => reach.profile one two ok⟩

theorem ranked (wide : 0 < r.width) (full : 2*r.width-2 ≤ r.work.cap) (i n : Nat) :
    ((keep r i n).map rank).Nodup := by
  rw [List.Nodup,List.pairwise_map]
  apply (distinct r i n).imp_of_mem
  intro x y hx hy apart eq
  obtain ⟨a,rfl,pa,_,_,pos⟩ := member hx
  obtain ⟨b,rfl,pb,_,_,_⟩ := member hy
  change distance a = distance b at eq
  rcases Nat.le_total b a with le|le
  · exact apart.1 (replaces wide pa pb pos (Nat.le_of_eq eq) (Direct.ceiling pa full le _))
  · exact apart.2 (replaces wide pb pa pos (Nat.le_of_eq eq.symm) (Direct.ceiling pb full le _))

theorem fourteen (wide : 0 < r.width) (full : 2*r.width-2 ≤ r.work.cap) (i n : Nat) :
    (keep r i n).length ≤ 14 := by
  have bound := (ranked wide full i n).length_le_of_subset (l₂ := List.range 14) (by
    intro x hit
    obtain ⟨t,mem,rfl⟩ := List.mem_map.mp hit
    obtain ⟨d,rfl,lo,_,hi,_⟩ := member mem
    exact List.mem_range.mpr (range lo hi))
  rwa [List.length_map,List.length_range] at bound

theorem slotted (wide : 0 < r.width) (i n : Nat) :
    ((keep r i n).map (slot r.width)).Nodup := by
  rw [List.Nodup,List.pairwise_map]
  apply (distinct r i n).imp_of_mem
  intro t u ht hu apart eq
  obtain ⟨a,rfl,pa,_,_,pos⟩ := member ht
  obtain ⟨b,rfl,pb,_,_,_⟩ := member hu
  change min r.width a = min r.width b at eq
  by_cases same : a = b
  · subst a;exact apart.1 ((Test.flat fixedPrice 10).order r.width r.work.cap |>.refl _)
  rcases Nat.le_total (distance a) (distance b) with le|le
  · exact apart.1 (replaces wide pa pb pos le (far (by omega) _ _ _))
  · exact apart.2 (replaces wide pb pa pos le (far (by omega) _ _ _))

theorem width (wide : 0 < r.width) (i n : Nat) : (keep r i n).length ≤ min r.width r.work.cap := by
  have bound := (slotted wide i n).length_le_of_subset
    (l₂ := List.range' 1 (min r.width r.work.cap)) (by
      intro x hit
      obtain ⟨t,mem,rfl⟩ := List.mem_map.mp hit
      obtain ⟨d,rfl,lo,room,_⟩ := member mem
      rw [List.mem_range'_1,slot];omega)
  rwa [List.length_map,List.length_range'] at bound

end RCompress.Deflate.JointFixed
