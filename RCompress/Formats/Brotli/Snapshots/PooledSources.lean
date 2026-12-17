import RCompress.Formats.Brotli.Snapshots.PooledRows
import RCompress.Formats.Brotli.Snapshots.WordResolution
import RCompress.Formats.Shared.Masks.StagedBindings

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

namespace Palette

namespace Pool
open Shared Shared.Masks

def bindSource (l : Library) (p : Collection) (b : Binding) : Source :=
  ⟨l.dict b,p[l.key b]?.getD #[]⟩

def install (f : Builder) (l : Library) (xs : List Need) (bs : List Binding) :=
  let p := allocate f l xs
  bs.map (bindSource l p)

theorem same {l : Library} {a b : Binding} (same : l.key a = l.key b) (p : Collection) :
    (bindSource l p a).rows = (bindSource l p b).rows := by simp [bindSource,same]

theorem prepared {f : Builder} (ok : Verified f) (l : Library) (xs : List Need)
    (bs : List Binding) : ∀ p ∈ install f l xs bs, Good p := by
  intro p h
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
  exact ⟨f,demand xs (l.key b),ok,by simp only [bindSource,sharedAt,Option.getD_some]⟩

theorem aligned (f : Builder) (s : Standard) (t : Tables) (xs : List Need) :
    (install f (library s t) xs t.map.pairs).map Source.dict = t.dictionaries s := by
  simp [install,bindSource,List.map_map,Function.comp_def,Library.entry]

theorem hit {f : Builder} (ok : Verified f) (l : Library) (policy : Policy)
    {bs : List Binding} {b : Binding} {i : Nat} (ib : bs[i]? = some b)
    {n j : Nat} (lo : 4 ≤ n) (hi : n ≤ 31)
    (cap : j < policy i b) (present : j < population (l.dict b).words.depths n) :
    let p := bindSource l (allocate f l (requests l policy bs)) b
    let word := (l.dict b).words.fetch n j
    Palette.resolve p.rows n j word.length = some (image word) := by
  have large := Shared.Masks.enough l policy ib
  simp only [bindSource,sharedAt,Option.getD_some,fetchAt ok]
  rw [ite_eq_left (by omega)]

end Pool

end Palette

end RCompress.Brotli.Snapshots
