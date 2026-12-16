import RCompress.Formats.Zstd.Joint.ResidualProfile
import RCompress.Formats.Zstd.Joint.ResidualFilter
import RCompress.Algorithms.Waves.SearchSpace

namespace RCompress.Zstd.Joined.Stored.Compact
open LZ LZ.Wave LZ.Wave.Joint LZ.Wave.Alphabet

abbrev Entry := Row Position Unit

def labels (u : Bool) (i n : Nat) :=
  (Joint.cross (keys n) (Joint.cross ((litKind u).classes i) (Kind.sequences.classes (i/3)))).map
    fun z => Position.mk i z.1 ⟨z.2.1,z.2.2⟩

def size (u : Bool) (i n : Nat) :=
  (15*(n+1)+1) * (((litKind u).classes i).length * (Kind.sequences.classes (i/3)).length)

theorem capacity (u : Bool) (i n : Nat) : (labels u i n).length = size u i n := by
  simp only [labels,keys,size,List.length_map,Joint.cross_size,List.length_range]

theorem includes (u : Bool) (i : Nat) {ts : List Token} {n : Nat} (ok : ts.length ≤ n) :
    atRow u i ts ∈ labels u i n := by
  obtain ⟨inv,small⟩ := Joined.inverse (limited ts)
  have member : (account ts).1 ∈ keys n :=
    List.mem_map.mpr ⟨_,List.mem_range.mpr (by omega),inv⟩
  exact List.mem_map.mpr ⟨_,Joint.member member
    (Joint.member ((litKind u).contains i (Group.pool ts).length)
      (Kind.sequences.contains (i/3) (count ts))),rfl⟩

variable {a : Graph} {u : Bool} {w cap i : Nat} {x : Entry}

theorem aligned (limits : a.limits = Group.limits) (within : i ≤ a.input.size)
    (live : Viable (tariff u a.input.size).tariff a w cap i x) :
    x.code.state = atRow u i x.tokens ∧ x.code.bits + 16 = settled u x.tokens := by
  have legal := Graph.legal_route live.1
  rw [limits,Parse] at legal
  have fits : (LZ.remaining a.input i).length ≤ a.input.size := by
    rw [remaining_length];omega
  have h := account_for u legal fits
  dsimp only at h
  rw [remaining_length,Nat.sub_sub_self within] at h
  rw [(tariff u a.input.size).unique.mp live.2.2.1]
  exact h

theorem rows (limits : a.limits = Group.limits) (wide : 0 < w)
    (within : i ≤ a.input.size) {xs : List Entry}
    (ok : (Row.order Position Unit).Frontier (Viable (tariff u a.input.size).tariff a w cap i) xs) :
    let n := a.input.size-i
    xs.length ≤ size u i n * ((n+1)*w) := by
  have bound := Joint.profiles (states := labels u i (a.input.size-i)) ok wide (by
    intro x hit
    have live := ok.valid _ hit
    rw [(aligned limits within live).1]
    exact includes _ _ (Joint.path live).1)
  rwa [capacity] at bound

def countKeys (u : Bool) (i n : Nat) :=
  let literals := if u then 1+min i 4095+(if 32 ≤ i then 1 else 0) else 1+min i 4096
  let sequences := 1+min (i/3) 32511+(if 0 < i/3 then 1 else 0)
  (15*(n+1)+1)*(literals*sequences)

theorem computed (u : Bool) (i n : Nat) : size u i n = countKeys u i n := by
  obtain ⟨a,b,_⟩ := Kind.sizes i
  have c := (Kind.sizes (i/3)).2.2
  cases u <;> simp only [size,countKeys,litKind,ite_true,ite_false,Bool.false_eq_true,a,b,c]

end RCompress.Zstd.Joined.Stored.Compact
