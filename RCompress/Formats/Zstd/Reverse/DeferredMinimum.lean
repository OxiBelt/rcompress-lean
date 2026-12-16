import RCompress.Formats.Zstd.Reverse.DeferredUnique

namespace RCompress.Zstd.Backward.Deferred.Catalog
open LZ Wave

def InBlock (xs : Pending) :=
  ∃ head ts v, Expands Group.limits [] (head++ts) v ∧ v.length ≤ 131072 ∧
    Anchor.normal ts ∧ pending ts = xs

theorem observed {cap : Nat} (small : cap+19 ≤ 131072)
    {s : Pattern} (hit : s ∈ all (LZ.through cap)) : InBlock s.book := by
  have ⟨ok,fit⟩ := exact.mp hit
  exact Pattern.embedded ok fit small

theorem budget (cap : Nat) (small : cap+19 ≤ 131072) (size : Nat)
    (pack : Pending → Nat) (unpack : Nat → Pending)
    (ok : ∀ xs, InBlock xs → pack xs < size ∧ unpack (pack xs) = xs) :
    count cap ≤ size := by
  let ds := all (LZ.through cap)
  let f (s : Pattern) := pack s.book
  have unique : (ds.map f).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ (nodup cap)
    intro a b left right ne eq
    apply ne
    have same : pack a.book = pack b.book := eq
    have first := (ok _ (observed small left)).2
    rw [same,(ok _ (observed small right)).2] at first
    exact Pattern.injective (exact.mp left).1 (exact.mp right).1 first.symm
  have within : ds.map f ⊆ List.range size := by
    intro n h
    obtain ⟨s,hit,rfl⟩ := List.mem_map.mp h
    exact List.mem_range.mpr (ok _ (observed small hit)).1
  have le := unique.length_le_of_subset within
  rw [List.length_map,List.length_range] at le
  exact (entries cap) ▸ le

theorem width (bits : Nat) (encode : Pending → Wire.Bits) (decode : Wire.Bits → Pending)
    (ok : ∀ xs, InBlock xs → (encode xs).length = bits ∧ decode (encode xs) = xs) :
    56 ≤ bits := by
  have capacity := budget 131053 (by decide) (2^bits)
    (fun xs => Wire.value (encode xs)) (fun n => decode (Wire.low bits n)) (by
      intro xs valid
      obtain ⟨length,left⟩ := ok xs valid
      rw [← length,Wire.low_value]
      exact ⟨Wire.value_bound _,left⟩)
  have lower : 2^55 < count 131053 := by decide +kernel
  by_cases h : bits ≤ 55
  · have : (2 : Nat)^bits ≤ 2^55 := Nat.pow_le_pow_right (by decide) h
    exact (Nat.not_le_of_gt lower (Nat.le_trans capacity this)).elim
  · omega

def encode (n : Nat) (xs : Pending) :=
  Wire.low n (code 131071 (Pattern.read xs))

def decode (bs : Wire.Bits) := (recover 131071 (Wire.value bs)).book

theorem inverse {n : Nat} (fit : 56 ≤ n) {xs : Pending} (valid : InBlock xs) :
    (encode n xs).length = n ∧ decode (encode n xs) = xs := by
  obtain ⟨head,ts,_,src,_,_,rfl⟩ := valid
  obtain ⟨_,_,_,tail,_⟩ := expands_append.mp src
  have bound : Rebase.required ts ≤ 131071 := Rebase.window tail
  have fitKey := Pattern.within tail bound
  have low := fits56 (by decide : 131071 ≤ 131071) fitKey
  have cap := Nat.lt_of_lt_of_le low (Nat.pow_le_pow_right (by decide) fit)
  rw [encode,Pattern.recovers,Wire.low_length,decode,Wire.value_low cap,(exact_code fitKey).2]
  exact ⟨rfl,(Pattern.exact ts).2⟩

theorem threshold (n : Nat) :
    (∃ pack : Pending → Wire.Bits, ∃ read : Wire.Bits → Pending,
      ∀ xs, InBlock xs → (pack xs).length = n ∧ read (pack xs) = xs) ↔ 56 ≤ n := by
  constructor
  · rintro ⟨p,d,h⟩;exact width _ p d h
  · exact fun fit => ⟨encode n,decode,fun _ h => inverse fit h⟩

end RCompress.Zstd.Backward.Deferred.Catalog
