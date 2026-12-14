import RCompress.Formats.Deflate.AliasBody

namespace RCompress.Deflate.Variant
open Wire LZ

def Payload (ll dd : Alphabet) (w : Nat) (h out : Bytes) (bs : Bits) :=
  ∃ ts, Events ll dd ts bs ∧ Expands (Fused.policy w) h ts out

variable {ll dd : Alphabet} {w k : Nat} {h out : Bytes} {bs tail : Bits}

theorem trim :
    Payload ll dd w (truncate w h) out bs ↔ Payload ll dd w h out bs := by
  simp only [Payload,truncate,expands_trim]

theorem Payload.strict (ok : Fused.Within ll dd w h out bs) : Payload ll dd w h out bs := by
  obtain ⟨ts,events,run⟩ := ok
  exact ⟨_,Events.strict events,run⟩

def expand (ll dd : Alphabet) (w : Nat) (h : Bytes) (k : Nat) (bs : Bits) :
    Option (Bytes × Bits) := do
  let (ts,r) ← tokens ll dd (k+1) bs
  let p := Fused.policy w
  let (out,_) ← (feed p (start p h k) ts).toOption
  return (out,r)

theorem payload_iff :
    expand ll dd w h k bs = some (out,tail) ↔
      out.length ≤ k ∧ ∃ front, Payload ll dd w h out front ∧ bs = front++tail := by
  constructor
  · intro got
    obtain ⟨⟨ts,r⟩,hit,more⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨⟨a,state⟩,fed,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨_,_,body,rfl⟩ := tokens_iff.mp hit
    let p := Fused.policy w
    have ok : feed p (start p h k) ts = .ok (out,state) := by
      cases same : feed p (start p h k) ts with
      | error why => rw [same] at fed;contradiction
      | ok result => rw [same] at fed;cases fed;rfl
    obtain ⟨exec,le,_⟩ := feed_iff.mp ok
    exact ⟨le,_,⟨_,body,exec⟩,rfl⟩
  · rintro ⟨le,_,⟨ts,run,exec⟩,rfl⟩
    have fit : ts.length < k+1 := Nat.lt_succ_of_le (Nat.le_trans exec.progress le)
    have result := (feed_iff (k := k)).mpr ⟨exec,le,rfl⟩
    simp [expand,run.run fit,result,Except.toOption]

theorem retains (hit : Fused.read ll dd w h k bs = some (out,tail)) :
    expand ll dd w h k bs = some (out,tail) := by
  obtain ⟨le,_,ok,rfl⟩ := Fused.read_iff.mp hit
  exact payload_iff.mpr ⟨le,_,Payload.strict ok,rfl⟩

end RCompress.Deflate.Variant
