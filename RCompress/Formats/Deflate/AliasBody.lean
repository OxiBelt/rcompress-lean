import RCompress.Formats.Deflate.AliasRead
import RCompress.Formats.Deflate.Blocks

namespace RCompress.Deflate.Variant
open Wire LZ

inductive Events (ll dd : Alphabet) : List Token → Bits → Prop where
  | endCode {bs} : Event ll dd none bs → Events ll dd [] bs
  | next {t ts bs tail} : Event ll dd (some t) bs → Events ll dd ts tail →
      Events ll dd (t::ts) (bs++tail)

def tokens (ll dd : Alphabet) : Nat → Reader (List Token)
  | 0,_ => none
  | fuel+1,bs => do
    let (i,next) ← read ll dd bs
    match i with
    | none => return ([],next)
    | some t =>
      let (ts,r) ← tokens ll dd fuel next
      return (t::ts,r)

variable {ll dd : Alphabet} {ts : List Token} {bs rest : Bits} {fuel : Nat}

theorem Events.strict (ok : BodySpec ll dd ts bs) : Events ll dd ts bs := by
  induction ok with
  | endCode stop => exact .endCode (.normal stop)
  | next item _ ih => exact .next (.normal item) ih

theorem Events.length (ok : Events ll dd ts bs) : ts.length < bs.length := by
  induction ok with
  | endCode stop => exact positive stop
  | next item _ ih =>
    have := positive item
    rw [List.length_cons,List.length_append];omega

theorem Events.run (ok : Events ll dd ts bs) (limit : ts.length < fuel) (tail : Bits) :
    tokens ll dd fuel (bs++tail) = some (ts,tail) := by
  induction ok generalizing fuel with
  | endCode stop =>
    cases fuel with
    | zero => contradiction
    | succ => rw [tokens,consume stop];rfl
  | next item _ ih =>
    cases fuel with
    | zero => contradiction
    | succ k =>
      rw [tokens,List.append_assoc,consume item]
      simp only [Option.bind_eq_bind,Option.bind_some,ih (Nat.lt_of_succ_lt_succ limit),Option.pure_def]

theorem tokens_iff :
    tokens ll dd fuel bs = some (ts,rest) ↔
      ts.length < fuel ∧ ∃ a, Events ll dd ts a ∧ bs = a++rest := by
  constructor
  · intro got
    induction fuel generalizing ts bs with
    | zero => contradiction
    | succ k ih =>
      rw [tokens] at got
      obtain ⟨⟨i,tail⟩,hit,more⟩ := Option.bind_eq_some_iff.mp got
      obtain ⟨a,item,rfl⟩ := sound hit
      cases i with
      | none =>
        cases more
        exact ⟨Nat.zero_lt_succ _,_,.endCode item,rfl⟩
      | some t =>
        obtain ⟨⟨us,r⟩,next,eq⟩ := Option.bind_eq_some_iff.mp more
        cases eq
        obtain ⟨fit,b,data,rfl⟩ := ih next
        exact ⟨Nat.succ_lt_succ fit,_,.next item data,(List.append_assoc ..).symm⟩
  · rintro ⟨fit,_,ok,rfl⟩;exact ok.run fit _

theorem unique {a b x y : Bits} {us : List Token}
    (left : Events ll dd ts a) (right : Events ll dd us b) (same : a++x = b++y) :
    ts = us ∧ a = b ∧ x = y := by
  let f := ts.length+us.length+1
  have l := left.run (by unfold f;omega : ts.length < f) x
  have r := right.run (by unfold f;omega : us.length < f) y
  rw [same,r] at l
  cases l
  exact ⟨rfl,List.append_cancel_right same,rfl⟩

end RCompress.Deflate.Variant
