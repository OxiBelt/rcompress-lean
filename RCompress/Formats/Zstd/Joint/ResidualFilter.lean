import RCompress.Formats.Zstd.Joint.ResidualSolver
import RCompress.Formats.Zstd.Joint.ExplicitOffers

namespace RCompress.Zstd.Joined.Stored.Compact
open LZ LZ.Wave LZ.Wave.Joint

variable {r : Request} {d e n : Nat}

theorem simulation (r : Request) (low : Offsets.price d ≤ Offsets.price e) :
    Simulates (program r).tariff (.copy d n) (.copy e n) := by
  intro s o mem
  obtain rfl := List.mem_singleton.mp mem
  have ⟨same,cheap⟩ := Offsets.comparable s.late low n
  refine ⟨_,List.mem_singleton.mpr rfl,?_,?_⟩
  · simp only [program,tariff,act,Token.size,same,deposit,dl,ds]
  · simp only [program,tariff,act,Token.size,deposit,dl,ds]
    exact Nat.add_le_add_right (Nat.add_le_add_right cheap _) _

variable {a : Graph} {w cap i : Nat} {t u : Token}

theorem transfer (r : Request) (long : 3 ≤ a.limits.minLength)
    (one : a.Allowed i t) (two : a.Allowed i u)
    (ok : Replaces machine.tariff w cap t u) :
    Replaces (program r).tariff w cap t u := by
  obtain ⟨len,code,order⟩ := ok
  refine ⟨len,?_,order⟩
  cases t <;> cases u
  case lit.lit =>
    have eq := (LZ.literal.mp one.1).symm.trans (LZ.literal.mp two.1)
    cases eq
    exact fun _ o h => ⟨o,h,rfl,Nat.le_refl _⟩
  case lit.copy =>
    have := (edge_copy.mp two.1).1.2.2.1
    simp only [Token.size] at len;omega
  case copy.lit =>
    have := (edge_copy.mp one.1).1.2.2.1
    simp only [Token.size] at len;omega
  case copy.copy d n e m =>
    change n = m at len
    subst m
    exact simulation r (Offsets.exact.mp code)

def selector (r : Request) :
    Joint.Selector (program r).tariff r.work.restricted r.width r.work.cap :=
  let old := Offsets.selector r.work.restricted (Nat.le_refl _) r.width r.work.cap
  { edges := old.edges
    allowed := old.allowed
    covers := by
      intro i t edge fits
      obtain ⟨u,hit,rep⟩ := old.covers i t edge fits
      exact ⟨u,hit,transfer r (Nat.le_refl _) (old.allowed i u hit).1 edge rep⟩ }

def filtered (r : Request) := r.work.usingSelector (program r).tariff (selector r)

theorem global {σ τ : Type} {g : Tariff σ τ} {xs : List (Solution σ τ)}
    (all : r.work.Full) (ok : Answer g r.work.routes r.width r.work.cap xs) :
    Answer g r.work.domain r.width r.work.cap xs := by
  apply ok.change
  intro ts room
  have lim : min r.work.limits.window r.work.cap ≤ r.work.depth :=
    Nat.le_trans (Nat.min_le_right ..) all.2
  exact (and_iff_left room).symm.trans
    (HistoryGraph.route.symm.trans
      ((HistoryGraph.total all.1 lim).trans ((and_iff_left room).trans (parse_initial ..))))

theorem selected (wide : 0 < r.width) :
    Answer (program r).tariff r.work.routes r.width r.work.cap (filtered r) :=
  r.work.selected _ _ wide

theorem prices (small : r.source.length ≤ 131072) (wide : 0 < r.width) (all : r.work.Full)
    (p : Price) : p ∈ (frontier (filtered r)).map view ↔ p ∈ Product.reference r :=
  (projection (accurate small) (global all (selected wide))).trans Product.exact.symm

end RCompress.Zstd.Joined.Stored.Compact
