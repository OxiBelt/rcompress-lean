import RCompress.Algorithms.EntryPeek

namespace RCompress.Container.Access
open Wire

/-- Keep the initial sample. Fetch the uncovered suffix only. -/
def retained (width : Nat) (s : Region) : Option (Row × Nat) := do
  let initial := s.sample width
  let ((ptr,len),d) ← (lengths.run initial).map fun (x,n,_) => (x,n)
  if d+len ≤ s.count ∧ len ≤ 599 then
    let partialBytes := (initial.drop d).take len
    let need := d+len-width
    let rest := if need = 0 then [] else (s.advance width).sample need
    let r ← recover ⟨ptr,partialBytes++rest⟩
    return (r,d+len)
  else none

theorem header_bound {bs : Bytes} {ptr len : Nat} (ok : lengths.accepts (ptr,len) bs) :
    2 ≤ bs.length ∧ bs.length ≤ 18 := by
  obtain ⟨_,_,a,b,rfl⟩ := lead_iff.mp ok
  rw [List.length_append];have := Varint.bound a;have := Varint.bound b;omega

theorem header_peek {width : Nat} (cap : 18 ≤ width) (s : Region) :
    s.probe lengths width = s.probe lengths 18 := by
  apply Option.ext
  rintro ⟨⟨ptr,len⟩,d⟩
  rw [Region.probe_iff,Region.probe_iff]
  constructor
  · rintro ⟨bs,r,h,rfl,_,eq⟩;exact ⟨_,_,h,rfl,(header_bound h).2,eq⟩
  · rintro ⟨bs,r,h,rfl,fit,eq⟩;exact ⟨_,_,h,rfl,Nat.le_trans fit cap,eq⟩

theorem merge {d width : Nat} (le : d ≤ width) (s : Region) (len : Nat) :
    ((s.sample width).drop d).take len ++
      (if d+len-width = 0 then [] else (s.advance width).sample (d+len-width)) =
    (s.advance d).sample len := by
  simp only [Region.sample_eq,Region.drop_eq,List.drop_take,List.take_take]
  split
  next done => rw [Nat.min_eq_left (by omega),List.append_nil]
  next more =>
    rw [Nat.min_eq_right (by omega)]
    have eq : s.bytes.drop width = (s.bytes.drop d).drop (width-d) := by
      rw [List.drop_drop,Nat.add_sub_cancel' le]
    rw [eq,← List.take_add,show width-d+(d+len-width) = len by omega]

theorem retained_eq {width : Nat} (cap : 18 ≤ width) (s : Region) :
    retained width s = staged s := by
  have pair : (Option.map (fun (x,n,_) => (x,n)) (lengths.run (s.sample width))) =
      s.probe lengths 18 := header_peek cap s
  simp only [retained,pair,staged]
  cases hit : s.probe lengths 18 with
  | none => rfl
  | some value =>
    obtain ⟨⟨ptr,len⟩,d⟩ := value
    obtain ⟨_,_,_,_,small,_⟩ := Region.probe_iff.mp hit
    simp only [Option.bind_eq_bind,Option.bind_some,merge (Nat.le_trans small cap)]

end RCompress.Container.Access
