import RCompress.Formats.Container.SegmentPeak
import RCompress.Formats.Container.PlacementVector

namespace RCompress.Container.Stream.Pressure
open Wire Route

theorem control {p : Policy} {s : Brotli.Standard} {k : Nat} {u v : Position} {c : Chunk}
    (ok : advance (Extraction.driver p s k).push u c = some v) :
    LayoutState.attempt p.profile u.2.1 ⟨u.1,c⟩ = some v.2.1 := by
  rw [advance,Extraction.driver,Sink.checked] at ok
  obtain ⟨w,run,rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨a,first,later⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨b,_,done⟩ := Option.bind_eq_some_iff.mp later
  cases done
  exact first

theorem noIndex (x : ProfileOrder.Code false) : ProfileOrder.next false x .other = 0 := by
  rw [ProfileOrder.next]
  cases ProfileOrder.unpack x.toNat <;> rfl

theorem exposed {p : Profile} {z z' : LayoutState} {i n : Nat} {field : Bytes}
    {d : Directory} (ok : LayoutState.attempt p z (directoryChunk i n field d) = some z') :
    Match.alive (z.pending.announce i d) = some z'.pending := by
  rw [← directory_eq] at ok
  obtain ⟨q,live,yes⟩ := Option.bind_eq_some_iff.mp ok
  cases z with
  | compact c =>
    simp only [keep,updated,detach,noIndex,LayoutState.dead,beq_self_eq_true,
      ↓reduceIte] at yes
    contradiction
  | extended c tail debt =>
    rw [keep] at yes
    split at yes
    · contradiction
    · cases yes;exact live

theorem promise {p : Profile} {z z' : LayoutState} {i n : Nat} {field xs : Bytes}
    {d : Directory} (ok : LayoutState.attempt p z (directoryChunk i n field d) = some z')
    (bytes : d.Word xs) :
    max (Occupancy.before reader active (.initial i z.pending) (9::xs)) z'.pending.volume =
    max z.pending.volume z'.pending.volume := by
  have h := Match.packet z.pending i [xs]
  simp only [Match.directory,Consumer.regroup,List.flatten_cons,List.flatten_nil,List.append_nil,
    Directory.parse_iff.mpr bytes,Option.bind_some,exposed ok] at h
  cases eq : z.pending with
  | prior rev =>
    rw [eq] at h
    exact directory (rev := rev) (i := i) (xs := xs) h
  | due | mismatch => rw [eq] at h;contradiction

theorem tag {h : Header} {a : Bytes} (ok : Header.parser.accepts h a) :
    ∃ b rest, a = b::rest ∧ b ≠ 0 ∧ b ≠ 9 := by
  obtain ⟨_,head,_⟩ := Header.valid ok
  cases a with
  | nil => contradiction
  | cons b bs =>
    have eq := Option.some.inj head
    have bounds := Kind.range h.kind
    have le : b.toNat = h.kind.code := by
      rw [eq,UInt8.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
    exact ⟨b,bs,rfl,by intro e;rw [e] at le;simp at le;omega,
      by intro e;rw [e] at le;simp at le;omega⟩

end RCompress.Container.Stream.Pressure

namespace RCompress.Container.Stream.Pressure
open Wire Route

/-- Peak variable payload beyond the unchanged incoming queue.
    The outgoing queue is billed at the receiving boundary. -/
def extra (c : Chunk) :=
  match c.value with
  | .directory _ | .padding _ => 0
  | .content .. | .footer _ => c.payloadSize-1

def localPeak (past future : Nat) (c : Chunk) := max (past+extra c) future

theorem exact {p : Profile} {z z' : LayoutState} {i : Nat} {c : Chunk} {xs : Bytes}
    (pass : LayoutState.attempt p z ⟨i,c⟩ = some z')
    (bytes : c.value.Word xs) (size : xs.length = c.payloadSize) :
    max z.pending.volume
      (max (Occupancy.before reader active (.initial i z.pending) xs) z'.pending.volume) =
    localPeak z.pending.volume z'.pending.volume c := by
  obtain ⟨field,n,v⟩ := c
  change v.Word xs at bytes
  change xs.length = n at size
  subst n
  cases bytes with
  | padding n =>
    cases n with
    | zero =>
      rw [List.replicate_zero,Occupancy.before]
      simp [localPeak,extra]
    | succ n =>
      rw [List.replicate_succ,zero]
      simp only [localPeak,extra,Nat.add_zero];omega
  | directory h =>
    rw [promise pass h]
    simp only [localPeak,extra,Nat.add_zero];omega
  | footer h =>
    rw [regular _ _ _ _ (by decide) (by decide)]
    simp only [localPeak,extra,List.length_cons];omega
  | content b h =>
    obtain ⟨v,rest,rfl,nz,other⟩ := tag h
    rw [List.cons_append,regular _ _ _ _ nz other]
    simp only [localPeak,extra,List.length_cons];omega

end RCompress.Container.Stream.Pressure
