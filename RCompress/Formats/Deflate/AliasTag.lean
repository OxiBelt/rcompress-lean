import RCompress.Cost.UnusedAlias

namespace RCompress.Deflate.Variant
open LZ Wire RCompress.Deflate.Dynamic

inductive Tag (b : Books) : List Token → Bits → Nat → Prop where
  | stop {a} : ItemSpec b.ll b.dd none a → Tag b [] a 0
  | regular {t ts a z k} : ItemSpec b.ll b.dd (some t) a → Tag b ts z k →
      Tag b (t::ts) (a++z) k
  | extra {d ts z k} : canUse b.ll b.dd d → Tag b ts z k →
      Tag b (.copy d 258::ts) (alternate b d++z) (k+1)

namespace Tag
variable {ts : List Token} {bs : Bits} {b : Books} {k : Nat}

theorem tagged : Events b.ll b.dd ts bs ↔ ∃ n, Tag b ts bs n := by
  constructor
  · intro data
    induction data with
    | endCode last =>
      cases last with
      | normal ordinary => exact ⟨_,.stop ordinary⟩
    | next item _ ih =>
      obtain ⟨k,tail⟩ := ih
      rcases encoding.mp item with yes|⟨_,eq,can,rfl⟩
      · exact ⟨_,.regular (item_encoding.mpr yes) tail⟩
      · cases eq
        exact ⟨_,.extra can tail⟩
  · rintro ⟨k,proof⟩
    induction proof with
    | stop item => exact .endCode (.normal item)
    | regular item _ ih => exact .next (.normal item) ih
    | extra can _ ih => exact .next (encoding.mpr (Or.inr ⟨_,rfl,can,rfl⟩)) ih

theorem ordinary_only : Tag b ts bs 0 ↔ BodySpec b.ll b.dd ts bs := by
  constructor
  · intro tag
    generalize eq : 0 = n at tag
    induction tag with
    | stop item => exact .endCode item
    | regular item _ ih => exact .next item (ih eq)
    | extra => contradiction
  · intro valid
    induction valid with
    | endCode item => exact .stop item
    | next item _ ih => exact .regular item ih

theorem length (tag : Tag b ts bs k) :
    bs.length + k*ordinary b =
      (body b.ll b.dd ts).length + k*(extension b+5) := by
  induction tag with
  | stop item =>
    obtain ⟨_,rfl⟩ := item_encoding.mp item
    simp [body]
  | regular item _ ih =>
    obtain ⟨_,rfl⟩ := item_encoding.mp item
    rw [body,List.length_append,List.length_append];omega
  | @extra d ts z k can _ ih =>
    have hit := std_cost b d
    unfold standard at hit
    rw [body,List.length_append,List.length_append,hit,alt_cost,Nat.succ_mul,Nat.succ_mul]
    omega

theorem conditions (tag : Tag b ts bs k) :
    k ≤ count258 ts ∧ (0 < k → 0 < extension b) ∧
      (k < count258 ts → 0 < ordinary b) := by
  induction tag with
  | stop => simp [count258]
  | @regular t ts a z k item _ ih =>
    cases t with
    | lit => exact ih
    | copy d n =>
      by_cases eq : n = 258
      · subst n
        have live := ((strict_iff ..).mp (item_encoding.mp item).1).2
        rw [count258,ite_eq_left rfl]
        exact ⟨by omega,ih.2.1,fun _ => live⟩
      · rw [count258,ite_eq_right eq];exact ih
  | extra yes _ ih =>
    have eq := ((extra_iff ..).mp yes).2
    rw [count258,ite_eq_left rfl]
    exact ⟨by omega,fun _ => eq,fun le => ih.2.2 (by omega)⟩

end Tag
end RCompress.Deflate.Variant
