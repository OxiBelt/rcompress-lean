import RCompress.Cost.BlockPatchSize

namespace RCompress.Zstd.Compact
open Seq.Count Literals.Short

variable {p : Rule} {b other : Block} {c : Context} {old new : Tracks} {h out : Bytes}

theorem again (p : Rule) (xs : Bytes) : shrink p (shrink p xs) = shrink p xs := by
  by_cases unchanged : shrink p xs = xs
  · rw [unchanged,unchanged]
  obtain ⟨_,_,ok,rfl⟩ := triggered unchanged
  rw [wide_case ok,canonical (by have := ok.1;omega)]

theorem stable (p : Rule) (b : Block) : patch p (patch p b) = patch p b := by
  rw [patch, (layout p b).2]
  split
  next coded =>
    have eq := (show patch p b = _ from by rw [patch,ite_eq_left coded])
    rw [eq]
    cases hit : divide b.payload with
    | some v =>
      obtain ⟨head,a,r⟩ := v
      simp only [edit,replace hit,again]
    | none => simp [hit]
  next => rfl

/-- Vary only the two spellings. Keep literal data, lane layout,
    sequence count and the entire post-count tail fixed. -/
inductive Variant (p : Rule) (b : Block) : Block → Prop where
  | same : b.kind ≠ 2 → Variant p b b
  | recode {h : Literals.Header} {a r hdr original : Bytes} {n : Nat} {pre cnt : Bytes} :
    b.kind = 2 → Literals.HeaderSpec h hdr → a.length = h.packed →
    Spells p n original → b.payload = hdr++a++(original++r) →
    Literals.HeaderSpec h pre → Seq.Amount n cnt →
    Variant p b ⟨b.last,2,(pre++a++(cnt++r)).length,pre++a++(cnt++r)⟩

theorem least_size (alt : Variant p b other) :
    (patch p b).bytes.length ≤ other.bytes.length := by
  cases alt with
  | same => exact (charge ..).1
  | @recode head a r hdr original n pre cnt kind left len countEq eq right next =>
    have lit := (divide_iff (r := original++r) (xs := b.payload)).mpr ⟨len,_,left,eq⟩
    have number : Seq.Count.read p (original++r) = some (n,r) :=
      exact.mpr ⟨_,countEq,rfl⟩
    have cap := (least right).2.1
    have bound := minimum (q := .firstByte) number (front := cnt) (Or.inl next)
    rw [patch,ite_eq_left kind,lit,Block.length,Block.length]
    simp only [edit,List.length_append] at bound ⊢
    omega

theorem feasible (ok : AllowsPart p c old h b out new) : Variant p b (patch p b) := by
  cases ok with
  | raw raw =>
    have kind : b.kind ≠ 2 := by cases raw <;> simp
    rw [patch,ite_eq_right kind];exact .same kind
  | @coded a z pool book qs tables out reps kind eq lit seq run cap =>
    have has : ∃ cnt r n, Spells p n cnt ∧ z = cnt++r := by
      rcases seq with seq|⟨rfl,rfl,_,_⟩
      · cases seq with
        | none num => exact ⟨_,[],0,Or.inl num,by simp⟩
        | some _ num _ _ => exact ⟨_,_,_,Or.inl num,List.append_assoc ..⟩
      · exact ⟨[128,0],[],0,Or.inr ⟨rfl,rfl,rfl⟩,rfl⟩
    obtain ⟨cnt,r,n,num,rfl⟩ := has
    cases lit with
    | @block head hdr data _ _ left len _ =>
      have found := (divide_iff (xs := b.payload) (r := cnt++r)).mpr ⟨len,_,left,eq⟩
      have hit : Seq.Count.read p (cnt++r) = some (n,r) := exact.mpr ⟨_,num,rfl⟩
      rw [patch,ite_eq_left kind,found]
      simp only [edit,kind,rewrite hit]
      exact .recode kind left len num eq (least left).1 (Seq.amount_spec (normal num).1)

theorem unique_image (alt : Variant p b other) : patch .firstByte other = patch p b := by
  cases alt with
  | same kind => simp [patch,kind]
  | @recode head a r hdr original n pre cnt kind left len countEq eq right next =>
    have src := (divide_iff (r := original++r) (xs := b.payload)).mpr ⟨len,_,left,eq⟩
    have dst := (divide_iff (r := cnt++r) (xs := pre++a++(cnt++r))).mpr ⟨len,_,right,rfl⟩
    have one : Seq.Count.read p (original++r) = some (n,r) := exact.mpr ⟨_,countEq,rfl⟩
    have two : Seq.Count.read .firstByte (cnt++r) = some (n,r) := exact.mpr ⟨_,Or.inl next,rfl⟩
    simp only [patch,kind,↓reduceIte,src,dst,edit,rewrite one,rewrite two]

theorem preserved (alt : Variant p b other) (c : Context) (old : Tracks) (h : Bytes) (k : Nat) :
    part c old h k other = step p c old h k b := by
  rw [← identical,unique_image alt,simulate]

end RCompress.Zstd.Compact
