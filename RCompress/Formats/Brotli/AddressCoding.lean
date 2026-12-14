import RCompress.Formats.Brotli.Compressed
import RCompress.Formats.Brotli.AddressSound

namespace RCompress.Brotli.Resize
open Wire

def CompressedTrace (e : Environment) (h : History) (n : Nat) (result : History)
    (bits : Bits) (ss : List Site) :=
  ∃ s c a b, (coding e.large).accepts (s,c) a ∧ Traced e c s h n result b ss ∧ bits = a++b

def coded (e : Environment) (h : History) (n : Nat) (bits : Bits) (peak : Nat) :
    Option Observed := do
  let ((s,c),rest) ← (coding e.large).run bits
  audit e c s h n rest peak

variable {e : Environment} {h result : History} {k w peak : Nat}
  {bits : Bits} {ss : List Site} {seen : Observed}

theorem forget (e : Environment) (h : History) (n : Nat) (bits : Bits) (peak : Nat) :
    (coded e h n bits peak).map Observed.forget = compressed e h n bits := by
  rw [coded,compressed,compressedWith]
  cases (coding e.large).run bits with
  | none => rfl
  | some value =>
    obtain ⟨⟨s,c⟩,r⟩ := value
    exact erase e c s h n r peak

theorem trace_coded (got : coded e h k bits peak = some seen) :
    ∃ a ss, CompressedTrace e h k seen.output a ss ∧
      bits = a ++ seen.rest ∧ seen.peak = max peak (bound ss) := by
  obtain ⟨⟨⟨s,c⟩,r⟩,first,later⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨a,tag,front⟩ := (Grammar.run_iff ..).mp first
  obtain ⟨b,sites,run,tail,eq⟩ := observed later
  exact ⟨a++b,sites,⟨_,_,_,_,tag,run,rfl⟩,by rw [front,tail,List.append_assoc],eq⟩

theorem CompressedTrace.erase (tr : CompressedTrace e h k result bits ss) :
    Compressed e h k result bits := by
  obtain ⟨_,_,_,_,tag,run,eq⟩ := tr
  exact ⟨_,_,_,_,tag,run.erase,eq⟩

theorem CompressedTrace.transfer (tr : CompressedTrace e h k result bits ss)
    (agree : Stable e.sources.lz.size e.window w ss) :
    CompressedTrace (resize e w) h k result bits ss := by
  obtain ⟨_,_,_,_,tag,run,eq⟩ := tr
  exact ⟨_,_,_,_,tag,run.transfer agree,eq⟩

end RCompress.Brotli.Resize
