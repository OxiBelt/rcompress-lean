import RCompress.Formats.Deflate.Coupled.WindowChoice

namespace RCompress.Deflate.Coupled.Nibble
open RCompress.Deflate.Dynamic LZ Wire PrefixCode

def compress (xs : Bytes) := (choose xs).map (fun a => store a xs)

theorem noWindow (xs : Bytes) : compress xs = none ↔ ¬ ∃ a, Within a xs := by
  rw [compress,Option.map_eq_none_iff,skip]

theorem correctOutput {xs : Bytes} {out : Array UInt8} (hit : compress xs = some out) :
    Stream .complete 32768 [] xs out.toList ∧
    (∀ mode k, strict mode k out.toList = if xs.length ≤ k then some xs else none) ∧
    (∀ b, Within b xs → out.size ≤ (store b xs).size) ∧ out.size ≤ 14+xs.length/2 := by
  obtain ⟨a,ok,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨valid,minimum⟩ := chosen ok
  refine ⟨?_,roundtrip valid,minimum,(allocation a xs).2⟩
  rw [materialized]
  exact legal valid

theorem sufficient {xs : Bytes} {a : Window} (ok : Within a xs) :
    ∃ out, compress xs = some out ∧ out.size ≤ (tier a).bytes+xs.length/2+1 := by
  obtain ⟨b,h,_,le⟩ := costed ok
  exact ⟨_,by rw [compress,h];rfl,le⟩

theorem tiny (x : UInt8) : ∃ out, compress [x] = some out ∧
    (out.size = 12 ↔ Band.Region x.toNat) ∧ out.size ≤ Band.optimum x+1 := by
  obtain ⟨a,h,iff⟩ := single x
  refine ⟨store a [x],by rw [compress,h];rfl,?_⟩
  have charge := span a
  rw [(allocation _ _).1,show [x].length/2 = 0 by simp,Band.optimum]
  have price := charge.2.2.trans iff
  split
  next yes =>
    have := price.mpr yes
    exact ⟨⟨fun _ => yes,fun _ => by omega⟩,by omega⟩
  next no =>
    have ne := mt price.mp no
    exact ⟨⟨fun h => (ne (by omega)).elim,fun h => (no h).elim⟩,by omega⟩

end RCompress.Deflate.Coupled.Nibble
