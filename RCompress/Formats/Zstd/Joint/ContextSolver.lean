import RCompress.Formats.Zstd.Joint.PriceDominance
import RCompress.Formats.Zstd.Joint.PriceMaxima
import RCompress.Formats.Zstd.Joint.PendingParser
import RCompress.Algorithms.Waves.ContextRing

namespace RCompress.Zstd.Joined.Stored.Compact
open LZ LZ.Wave LZ.Wave.Joint Box LZ.Wave.Alphabet

/-- A price test can participate in the solver only after these
    independent terminal, replacement and continuation obligations. -/
structure Law where
  lower : Bool → Nat → Ledger → Ledger → Prop
  decideAt : Bool → Nat → Ledger → Ledger → Bool
  test : ∀ u i x y, decideAt u i x y ↔ lower u i x y
  trans : ∀ {u i x y z}, lower u i x y → lower u i y z → lower u i x z
  same : ∀ {x y : Ledger}, x.state = y.state → x.bits ≤ y.bits → ∀ u i, lower u i x y
  close : ∀ {u i x y}, lower u i x y →
    x.bits+(16+(x.state.late.resolve 0).2) ≤ y.bits+(16+(y.state.late.resolve 0).2)
  before : ∀ {u a i t x y}, BitPath.Live a → a.Allowed i t →
    Ready u (i+t.size) x → Ready u (i+t.size) y → lower u (i+t.size) x y →
    lower u i (extend u t x) (extend u t y)

def boxes : Law where
  lower := Lower
  decideAt := Box.check
  test _ _ _ _ := Box.correct
  trans := Lower.trans
  same := Box.same
  close := Box.final
  before ok edge one two low := Box.after ok edge one two low

namespace Law

variable (s : Law)

def accepts (u : Bool) (i : Nat) (x y : Entry) :=
  if Direct.Back.Better x.back y.back then s.decideAt u i x.code y.code else false

theorem decision (u : Bool) (i : Nat) (x y : Entry) :
    s.accepts u i x y ↔ s.lower u i x.code y.code ∧ Direct.Back.Better x.back y.back := by
  rw [accepts];split <;> simp [*,s.test]

def preference (u : Bool) (i : Nat) : Preference Entry where
  le x y := s.lower u i x.code y.code ∧ Direct.Back.Better x.back y.back
  dec x y := decidable_of_iff _ (s.decision u i x y)
  refl _ := ⟨s.same rfl (Nat.le_refl _) _ _,.refl _⟩
  trans x y := ⟨s.trans x.1 y.1,x.2.trans y.2⟩

def SoundRoutes (a : Graph) := ∀ i ts, a.Route i ts → Parse Group.limits a.input i ts

theorem readyRoute {a : Graph} (ok : BitPath.Live a) (legal : SoundRoutes a)
    {u : Bool} {w cap i : Nat} {x : Entry} (within : i ≤ a.input.size)
    (live : Viable (tariff u a.input.size).tariff a w cap i x) : Ready u i x.code := by
  have src := legal _ _ live.1
  have st := BitPath.state ok (Nat.zero_le _) live.1
  rw [BitPath.key,Joined.exact] at st
  have fits : (LZ.remaining a.input i).length ≤ a.input.size := by
    rw [remaining_length];omega
  have state := (account_for u src fits).1
  rw [remaining_length,Nat.sub_sub_self within] at state
  rw [(tariff u a.input.size).unique.mp live.2.2.1]
  refine ⟨?_,?_⟩
  · rw [Aligned,state];exact ⟨rfl,_,_,rfl⟩
  · rw [state];exact st

def model (u : Bool) {a : Graph} (ok : BitPath.Live a) (lim : SoundRoutes a)
    {w : Nat} (wide : 0 < w) (cap : Nat) :
    Relax (tariff u a.input.size).tariff a w cap where
  order := s.preference u
  same _ _ _ old := ⟨s.same old.1 old.2.1 _ _,old.2.2⟩
  earlier i t edge x y one two old v right := by
    obtain rfl := List.mem_singleton.mp right
    have cost := s.before ok edge (readyRoute ok lim edge.1.move.2 one)
      (readyRoute ok lim edge.1.move.2 two) old.1
    exact ⟨_,List.mem_singleton.mpr rfl,cost,
      Direct.Back.safer old.2 (one.good wide) (two.good wide) edge.1 cap⟩
  close i x y old cost paid := by
    change some (y.code.bits+(16+(y.code.state.late.resolve 0).2)) = some cost at paid
    cases paid
    exact ⟨_,rfl,s.close old.1,old.2.price⟩

def engine (law : Law) (r : Request) (small : r.source.length ≤ 131072) (wide : 0 < r.width) :
    Relax (program r).tariff r.work.restricted r.width r.work.cap := by
  have len : r.source.length = r.work.restricted.input.size := by
    simp [Work.restricted,HistoryGraph.clip,Work.input,Graph.indexed,Request.work]
  unfold program
  rw [len]
  apply law.model (single r.source) (Pending.live r small) _ wide _
  intro j ts path
  exact Graph.legal_route (HistoryGraph.route.mp path).1

def solutions (r : Request) :=
  if h : 0 < r.width ∧ r.source.length ≤ 131072 then
    (s.engine r h.2 h.1).search (selector r)
      (min (span r.work.restricted) r.source.length) 0
  else []

def search (r : Request) := frontier (s.solutions r)

variable {r : Request} {q : Price}

theorem answer (wide : 0 < r.width) (small : r.source.length ≤ 131072) :
    Answer (program r).tariff r.work.routes r.width r.work.cap (s.solutions r) := by
  rw [solutions,dite_eq_left ⟨wide,small⟩]
  have room := Ring.defaultSlots r.work.restricted r.work.history.length
  rw [r.work.remaining] at room
  apply ((s.engine r small wide).answer (selector r) wide room (Nat.zero_le _)).change
  intro ts enough
  exact HistoryGraph.route.trans (and_iff_left enough)

theorem exact (wide : 0 < r.width) (small : r.source.length ≤ 131072) (deep : r.work.Full) :
    q ∈ (s.search r).map view ↔ q ∈ Product.reference r :=
  (projection (accurate small) (global deep (s.answer wide small))).trans Product.exact.symm

theorem delivered (wide : 0 < r.width) (small : r.source.length ≤ 131072)
    {x : Solution Position Unit} (hit : x ∈ s.search r) :
    Expands Group.limits [] x.tokens r.source ∧
    (body x.tokens).length = (view x).1 ∧ x.run r.width r.work.cap [] = some r.source := by
  have ok := (s.answer wide small).valid x (Stored.selected hit)
  exact ⟨r.work.sound _ ok.1,(realized (accurate small) r.work.sound ok).2⟩

end Law
end RCompress.Zstd.Joined.Stored.Compact
