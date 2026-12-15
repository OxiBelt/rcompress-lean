import RCompress.Formats.Container.PacketCredit
import RCompress.Formats.Container.ActiveChunk

namespace RCompress.Container.Stream.Extraction

variable {p : Policy} {s : Brotli.Standard} {k cap pos j : Nat} {xs : Bytes}
  {layout : LayoutState} {m : Machine}

def Prefix (p : Policy) (s : Brotli.Standard) (k cap : Nat) (xs : Bytes)
    (pos : Nat) (layout : LayoutState) (m : Machine) (j : Nat) :=
  pos = xs.length ∧ ∃ f : Frame, f.WireWord xs ∧ Admitted cap f.chunks ∧
    f.entries.foldlM (LayoutState.attempt p.profile) (LayoutState.start p.profile f.flags) =
      some layout ∧ Run p s {} k f.entries m j

theorem trace : (driver p s k).Delivered cap xs (pos,layout,m,j) ↔
    Prefix p s k cap xs pos layout m j := by
  rw [Sink.Delivered,Prefix]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨f,u,wire,admitAll,begin,fold⟩
    change some (LayoutState.start p.profile f.flags,(({} : Machine),k)) = some u at begin
    cases begin
    rw [driver,Sink.lockstep] at fold
    obtain ⟨l,accepted,finish⟩ := Option.bind_eq_some_iff.mp fold
    obtain ⟨⟨t,i⟩,steps,eq⟩ := Option.map_eq_some_iff.mp finish
    cases eq
    exact ⟨_,wire,admitAll,accepted,execute_iff.mp ((execute_eq p s {} k f.entries).symm.trans steps)⟩
  · rintro ⟨f,wire,admitAll,accepted,run⟩
    refine ⟨f,(LayoutState.start p.profile f.flags,{},k),wire,admitAll,rfl,?_⟩
    rw [driver,Sink.lockstep,accepted,Option.bind_some]
    change (f.entries.foldlM (step p s) ({},k)).map _ = _
    rw [execute_eq,execute_iff.mpr run];rfl

end RCompress.Container.Stream.Extraction

namespace RCompress.Container.Stream.Extraction

variable {p : Policy} {s : Brotli.Standard} {k cap pos j : Nat} {xs : Bytes}
  {layout : LayoutState} {m : Machine}

theorem Prefix.invariant (ok : Prefix p s k cap xs pos layout m j) :
    pos = xs.length ∧ j ≤ k ∧ Collection.mass m.collected.bank.chunks+j = k ∧
    m.collected.volume+j ≤ k ∧
    ∃ f : Frame, f.WireWord xs ∧ Admitted cap f.chunks ∧
      layout = LayoutState.result p.profile f.flags f.entries ∧
      k = declared f.entries+j := by
  obtain ⟨location,f,wire,capAll,steps,run⟩ := ok
  have cost := run.cost
  have balance := run.balance
  rw [show ({} : Machine).collected.volume = 0 from rfl,Nat.zero_add,
      show Collection.mass ({} : Machine).collected.bank.chunks = 0 from rfl,Nat.zero_add] at cost
  exact ⟨location,cost.1,cost.2.2,cost.2.1,_,wire,capAll,
    LayoutState.passed _ _ _ steps,balance⟩

end RCompress.Container.Stream.Extraction

namespace RCompress.Container.Stream.Extraction

abbrev Checkpoint (cap : Nat) := Stage cap (LayoutState × State)

def suspended (p : Policy) (s : Brotli.Standard) (k cap : Nat) (parts : List Bytes) :=
  (driver p s k).paused cap parts

variable {p : Policy} {s : Brotli.Standard} {k cap pos j : Nat}
  {layout : LayoutState} {m : Machine} {t : Phase cap} {parts : List Bytes}

theorem boundary :
    suspended p s k cap parts = some (.words (.boundary (pos,layout,m,j))) ↔
      Prefix p s k cap parts.flatten pos layout m j := by
  rw [suspended,Sink.boundary_packets,trace]

theorem inside (hit : suspended p s k cap parts = some (.words (.inside (pos,layout,m,j) t))) :
    Prefix p s k cap (parts.flatten.take pos) pos layout m j ∧
      Waiting t (parts.flatten.drop pos) ∧ 0 < parts.flatten.length-pos ∧
      retained t ≤ parts.flatten.length-pos ∧ parts.flatten.length-pos < 9+min cap full := by
  obtain ⟨h,rest⟩ := Sink.decomposed hit
  exact ⟨trace.mp h,rest⟩

end RCompress.Container.Stream.Extraction
