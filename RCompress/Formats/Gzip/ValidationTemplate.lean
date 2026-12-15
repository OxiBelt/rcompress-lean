import RCompress.Formats.Gzip.ValidationTradeoff

namespace RCompress.Gzip.Subfields.Check.Fan

def Sensitive (a : Bytes) (j : Nat) :=
  ∃ b : Bytes, b.length = a.length ∧ accept b ≠ true ∧
    ∀ k, k ≠ j → a[k]? = b[k]?

theorem leading {a : Bytes} {j : Nat} (sensitive : Sensitive a j) (w : Bytes)
    (skip : ∀ b, accept (w++b) = true → accept b = true) :
    Sensitive (w++a) (w.length+j) := by
  obtain ⟨b,len,bad,same⟩ := sensitive
  refine ⟨w++b,by simp [len],fun h => bad (skip b h),?_⟩
  intro k ne
  by_cases lt : k < w.length
  · rw [List.getElem?_append_left lt,List.getElem?_append_left lt]
  · have le := Nat.le_of_not_gt lt
    rw [List.getElem?_append_right le,List.getElem?_append_right le]
    exact same _ (by omega)

theorem extend {a : Bytes} {j : Nat} (sensitive : Sensitive a j) (l : UInt8) :
    Sensitive (0::1::l::0::(List.replicate l.toNat 7 ++ a)) (4+l.toNat+j) := by
  let w : Bytes := [0,1,l,0] ++ List.replicate l.toNat 7
  have fee : w.length = 4+l.toNat := by simp [w] <;> omega
  rw [← fee]
  exact leading sensitive w (by
    intro b h
    change accept (0::1::l::0::(List.replicate l.toNat 7 ++ b)) = true at h
    have parse := ((consume ..).mp h).2.2
    rwa [show amount l 0 = l.toNat from rfl,List.drop_left' List.length_replicate] at parse)

theorem id_change (l h : UInt8) (bs : Bytes) : Sensitive (0::1::l::h::bs) 1 := by
  refine ⟨0::0::l::h::bs,rfl,fun yes => ((consume ..).mp yes).1 rfl,?_⟩
  rintro (_|_|k) ne <;> first | rfl | contradiction

theorem low_change (l h a : UInt8) (bs : Bytes)
    (bad : accept (0::1::a::h::bs) ≠ true) : Sensitive (0::1::l::h::bs) 2 := by
  refine ⟨0::1::a::h::bs,rfl,bad,?_⟩
  rintro (_|_|_|k) ne <;> first | rfl | contradiction

theorem high_change (l h a : UInt8) (bs : Bytes)
    (bad : accept (0::1::l::a::bs) ≠ true) : Sensitive (0::1::l::h::bs) 3 := by
  refine ⟨0::1::l::a::bs,rfl,bad,?_⟩
  rintro (_|_|_|_|k) ne <;> first | rfl | contradiction

end RCompress.Gzip.Subfields.Check.Fan

namespace RCompress.Gzip.Subfields.Check.Fan

theorem short_block (n : Nat) :
    accept (0::1::251::0::(List.replicate 252 7 ++ bytes (chain n))) ≠ true := by
  intro yes
  have next := ((consume ..).mp yes).2.2
  rw [show amount 251 0 = 251 from rfl,
    List.drop_append_of_le_length (by rw [List.length_replicate];decide),
    List.drop_replicate,show 252-251 = 1 by decide] at next
  change accept (7::bytes (chain n)) = true at next
  cases n with
  | zero =>
    have bad := positive next
    change [7] = ([] : Bytes) ∨ 4 ≤ 1 at bad
    simp at bad
  | succ n =>
    rw [spelling] at next
    exact ((consume ..).mp next).1 rfl

theorem early_sites (n : Nat) (lt : n < 255) {j : Nat} (lo : 1 ≤ j) (hi : j ≤ 3) :
    Sensitive (bytes (chain (n+1))) j := by
  rw [spelling]
  rcases (show j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl|rfl|rfl
  · exact id_change ..
  · exact low_change _ _ _ _ (short_block n)
  · apply high_change _ _ 255
    intro yes
    have bound := ((consume ..).mp yes).2.1
    rw [show amount 252 255 = 65532 from rfl,List.length_append,List.length_replicate,size] at bound
    omega

theorem chain_sites {n k j : Nat} (cap : n ≤ 255) (inside : k < n)
    (lo : 1 ≤ j) (hi : j ≤ 3) : Sensitive (bytes (chain n)) (256*k+j) := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero =>
      rw [Nat.mul_zero,Nat.zero_add]
      exact early_sites n (by omega) lo hi
    | succ k =>
      have prior := extend (ih (by omega) (k := k) (by omega)) 252
      rw [spelling,show 256*k.succ+j = 4+(252 : UInt8).toNat+(256*k+j) by
        rw [show (252 : UInt8).toNat = 252 from rfl];omega]
      exact prior

theorem first_low {l : UInt8} (ok : l.toNat ≤ 251) : Sensitive (bytes (layout l 0)) 2 := by
  rw [wire]
  apply low_change _ _ (UInt8.ofNat (l.toNat+2))
  intro hit
  have next := ((consume ..).mp hit).2.2
  have len : amount (UInt8.ofNat (l.toNat+2)) 0 = l.toNat+2 := by
    rw [amount,UInt8.toNat_ofNat',Nat.mod_eq_of_lt (by omega : l.toNat+2 < 2^8)]
    rfl
  rw [len,← List.drop_drop,payload,List.drop_left' List.length_replicate,
    show (255 : UInt8).toNat = 254+1 from rfl,spelling] at next
  change accept (252::0::_) = true at next
  exact ((consume ..).mp next).1 rfl

end RCompress.Gzip.Subfields.Check.Fan

namespace RCompress.Gzip.Subfields.Check.Fan

def inner (l : UInt8) :=
  (List.range 255).flatMap fun k =>
    let i := nextAt 0 l k
    [i+1,i+2,i+3]

theorem separate {l : UInt8} {j : Nat} (pos : j ∈ inner l) : 3 < j := by
  obtain ⟨k,_,mem⟩ := List.mem_flatMap.mp pos
  simp [nextAt] at mem;omega

theorem nodup (l : UInt8) : (inner l).Nodup := by
  rw [inner,List.Nodup,List.pairwise_flatMap]
  constructor
  · intro k _
    simp [List.pairwise_cons]
  · apply List.pairwise_lt_range.imp
    intro u v lt x first y last
    simp [nextAt] at first last
    omega

theorem size_inner (l : UInt8) : (inner l).length = 765 := by
  have h := sites_count l
  change ([1,2]++inner l).length = _ at h
  rw [List.length_append,show [1,2].length = 2 from rfl] at h
  omega

theorem distinct (l : UInt8) : (sites l).Nodup := by
  change ([1,2]++inner l).Nodup
  apply List.nodup_append.mpr
  refine ⟨by simp,nodup l,?_⟩
  intro x early y late
  have := separate late
  simp at early;omega

theorem essential {l : UInt8} (ok : l.toNat ≤ 251) {j : Nat} (observed : j ∈ sites l) :
    Sensitive (bytes (layout l 0)) j := by
  rw [sites,List.mem_append] at observed
  rcases observed with pair|rest
  · simp at pair
    rcases pair with rfl|rfl
    · rw [wire];exact id_change ..
    · exact first_low ok
  obtain ⟨k,inside,mem⟩ := List.mem_flatMap.mp rest
  have lt := List.mem_range.mp inside
  have count : ∃ d, 1 ≤ d ∧ d ≤ 3 ∧ j = 4+l.toNat+(256*k+d) := by
    simp [nextAt] at mem
    rcases mem with h|h|h
    · exact ⟨1,by decide,by decide,by omega⟩
    · exact ⟨2,by decide,by decide,by omega⟩
    · exact ⟨3,by decide,by decide,by omega⟩
  obtain ⟨d,lo,hi,eq⟩ := count
  rw [wire,payload,eq]
  exact extend (chain_sites (Nat.le_refl 255) lt lo hi) l

end RCompress.Gzip.Subfields.Check.Fan

namespace RCompress.Gzip.Subfields.Check.Fan
open Wire.Observation

theorem mandatory {a : Bytes} {s : List Nat} {j : Nat} (ok : accept a = true)
    (sensitive : Sensitive a j) (cert : Certificate accept a s) : j ∈ s := by
  by_cases seen : j ∈ s
  · exact seen
  obtain ⟨b,len,bad,same⟩ := sensitive
  have stable := cert b len (fun k mem => same k (fun eq => seen (eq ▸ mem)))
  exact False.elim (bad (by rw [stable,ok]))

theorem requires_all {l : UInt8} (ok : l.toNat ≤ 251) {s : List Nat}
    (cert : Certificate accept (bytes (layout l 0)) s) : sites l ⊆ s :=
  fun _ mem => mandatory (self (proof l 0)) (essential ok mem) cert

theorem least {l : UInt8} (ok : l.toNat ≤ 251) :
    Certificate accept (bytes (layout l 0)) (sites l) ∧
      ∀ s, Certificate accept (bytes (layout l 0)) s → 767 ≤ s.length := by
  refine ⟨(origin (self (proof l 0))).mp (proof l 0),?_⟩
  intro s cert
  rw [← sites_count l]
  exact (distinct l).length_le_of_subset (requires_all ok cert)

theorem payments {l : UInt8} (ok : l.toNat ≤ 251) {p : Reader}
    (correct : p.Correct (bytes (layout l 0)).length)
    (gain : (p.run (bytes (layout l 0))).2.length < 3*(layout l 0).length) :
    let trace := (p.run (bytes (layout l 0))).2
    sites l ⊆ trace ∧ trace.length = 767 ∧ 3 ∉ trace := by
  let trace := (p.run (bytes (layout l 0))).2
  have covered := requires_all ok (observation correct rfl)
  have lower := (distinct l).length_le_of_subset covered
  rw [sites_count] at lower
  rw [mass,UInt8.toNat_zero] at gain
  refine ⟨covered,by omega,?_⟩
  intro high
  have sub : (3 :: sites l) ⊆ trace := List.cons_subset.mpr ⟨high,covered⟩
  have too := (List.nodup_cons.mpr ⟨first l,distinct l⟩).length_le_of_subset sub
  rw [List.length_cons,sites_count] at too
  unfold trace at too
  omega

end RCompress.Gzip.Subfields.Check.Fan
