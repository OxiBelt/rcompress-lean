import RCompress.Cost.ReadyOther

namespace RCompress.Brotli.Micro.Space
open Wire Rolling

variable {k q : Nat} {sent : Bytes} {s : Resume.Stage} {bs : Bits}
  {u : State} {c d : Micro.Cursor k}

theorem stop_ok (valid : Rel sent u s) (budget : s.demand ≤ k)
    (calm : Resume.Settled k ⟨s,bs⟩) (fit : Fits q (.outer u))
    (clean : Clean bs (.outer u)) (guard : Raw.valid (Raw.split bs).1) :
    Fits q (.outer (shrink u (Raw.split bs).2)) := by
  cases valid with
  | @payload _ e b h last kind ok =>
    cases kind with
    | raw n =>
      obtain ⟨small,eq⟩ := Raw.split_ok bs
      have before : Raw.Safe k ⟨Raw.pending true e h last n,bs⟩ := ⟨budget,calm⟩
      rw [eq] at before
      have lo := Raw.short (xs := (Raw.split bs).2) before.fit small guard before.normal
      have same := congrArg List.length eq
      simp only [Raw.form,List.length_append,unpack_length] at same
      change n = 0 ∨ bs.length < 8 at clean
      have empty := List.length_eq_zero_iff.mp (show (Raw.split bs).2.length = 0 by omega)
      rw [empty,shrink,show b.add [] = b by simp [Bank.add]]
      exact fit
    | _ => exact fit
  | _ => exact fit

theorem clipped (fit : Fits q c.node) (clean : Clean c.suffix c.node)
    (final : ∃ v, Sim k sent c.node v ∧ Quiet k c.suffix v) (got : c.clip = some d) :
    Fits q d.node := by
  obtain ⟨u,bs,live⟩ := c
  obtain ⟨_,sim,calm⟩ := final
  dsimp only at *
  cases sim with
  | inner => cases got;exact fit
  | @outer a s valid cap =>
    let base := Rolling.Cursor.mk a bs (working live)
    change ((Rolling.clip base).bind (lift k)) = some d at got
    obtain ⟨z,eq,endAt⟩ := Option.bind_eq_some_iff.mp got
    rw [lift] at endAt
    split at endAt
    next =>
      cases endAt
      rw [Rolling.clip] at eq
      split at eq
      next =>
        dsimp only [base] at eq
        split at eq
        next guard =>
          cases eq
          exact stop_ok valid cap calm fit clean guard
        next => contradiction
      next => cases eq;exact fit
    next => contradiction

theorem parked {q : Nat} (fit : Fits q c.node) (eq : poll q c = .parked d) :
    Fits q d.node := by
  have ok : Safe q (pull q c) := run c.valid fit c.suffix
  obtain ⟨sent,v,h⟩ := c.valid
  have sim := (pull_ok h q).2
  rw [poll] at eq
  split at eq
  · contradiction
  · contradiction
  next parsed =>
    split at eq
    · contradiction
    next hit =>
      cases eq
      rw [parsed] at ok sim
      obtain ⟨_,s,_,quiet⟩ := sim
      exact clipped ok.1 ok.2 ⟨_,s,quiet⟩ hit
  next => contradiction

theorem ready {data : Bundle} {next : Unit → Micro.Cursor k}
    (pos : 0 < q) (fit : Fits q c.node) (eq : poll q c = .deliver data next) :
    data.first.size ≤ q ∧ Fits q (next ()).node ∧ (next ()).node.out.size = 0 := by
  have ok : Safe q (pull q c) := run c.valid fit c.suffix
  rw [poll] at eq
  split at eq
  · contradiction
  · contradiction
  · split at eq <;> contradiction
  next hit =>
    cases eq
    rw [hit] at ok
    exact ⟨ok.2.2,⟨ok.1,by rw [ok.2.1];exact pos⟩,ok.2.1⟩

theorem fresh (ctx : ContextTables) (src : Sources) (ext : Bool) (k : Nat) (pos : 0 < q) :
    Fits q (Micro.initial ctx src ext k).node := ⟨trivial,pos⟩

theorem refill (fit : Fits q c.node) (xs : Bytes) : Fits q (beginPacket c xs).node := fit

theorem restart (pos : 0 < q) (fit : Fits q c.node) (eq : poll q c = .parked d) :
    Fits q d.drain.node := by
  have ok := parked fit eq
  refine ⟨(drain d.node).1.symm ▸ ok.1,?_⟩
  change d.node.drain.out.size < q
  rw [(drain d.node).2];exact pos

end RCompress.Brotli.Micro.Space
