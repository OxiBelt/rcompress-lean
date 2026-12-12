import RCompress.Formats.Zstd.FSE.WriteCounts
import RCompress.Core.Tail

namespace RCompress.Zstd.FSE
open Wire

structure Description where
  log : Nat
  weights : Distribution
  deriving Repr, BEq, DecidableEq

def multiple (ps : Distribution) := 2 ≤ (ps.filter (· != 0)).length

instance (ps : Distribution) : Decidable (multiple ps) := by
  unfold multiple
  infer_instance

def Description.Valid (d : Description) (maxLog symbols : Nat) :=
  5 ≤ d.log ∧ d.log < 21 ∧ d.log ≤ maxLog ∧ d.weights.length ≤ symbols ∧
    multiple d.weights ∧ Fits (2^d.log) d.weights

def Description.bytes (d : Description) :=
  pack (low 4 (d.log-5) ++ putCounts (2^d.log) d.weights)

/-- Unused bits of the final octet are unrestricted. -/
def DescriptionSpec (maxLog symbols : Nat) (d : Description) (xs : Bytes) : Prop :=
  ∃ first body pad, Field 4 (d.log-5) first ∧ 5 ≤ d.log ∧ d.log ≤ maxLog ∧
    d.weights.length ≤ symbols ∧ multiple d.weights ∧
    Counts (2^d.log) d.weights body ∧ pad.length < 8 ∧ unpack xs = first ++ body ++ pad

def readDescription (maxLog symbols : Nat) (xs : Bytes) : Option (Description × Bytes) := do
  let (tag, rest) ← readLow 4 (unpack xs)
  let log := tag + 5
  if log ≤ maxLog then
    let (ps,tail) ← getCounts symbols (2^log) rest
    if multiple ps then some (⟨log,ps⟩, byteTail tail) else none
  else none

variable {maxLog symbols : Nat} {d : Description} {xs tail : Bytes}

theorem DescriptionSpec.valid (ok : DescriptionSpec maxLog symbols d xs) :
    d.Valid maxLog symbols := by
  obtain ⟨_,_,_,f,pos,cap,len,two,counts,_⟩ := ok
  have := (field_iff.mp f).1
  exact ⟨pos,by omega,cap,len,two,counts.fits⟩

theorem Description.Valid.emits (ok : d.Valid maxLog symbols) :
    DescriptionSpec maxLog symbols d d.bytes := by
  obtain ⟨pos,small,cap,len,two,fit⟩ := ok
  refine ⟨_,_,List.replicate (padding (low 4 (d.log-5) ++ putCounts (2^d.log) d.weights).length) false,
    field_iff.mpr ⟨by omega,rfl⟩,pos,cap,len,two,putCounts_spec fit,?_,?_⟩
  · rw [List.length_replicate]; exact Nat.mod_lt _ (by decide)
  · exact unpack_pack _

theorem DescriptionSpec.read (ok : DescriptionSpec maxLog symbols d xs) (tail : Bytes) :
    readDescription maxLog symbols (xs ++ tail) = some (d,tail) := by
  obtain ⟨first,body,pad,f,pos,cap,len,two,counts,short,eq⟩ := ok
  obtain ⟨fit,rfl⟩ := field_iff.mp f
  simp only [readDescription,unpack_append,eq,List.append_assoc,readLow_emit fit,
    Option.bind_eq_bind,Option.bind_some,Nat.sub_add_cancel pos,cap,↓reduceIte,
    counts.read len,two,byteTail_append short]

theorem description_iff :
    readDescription maxLog symbols xs = some (d,tail) ↔
      ∃ front, DescriptionSpec maxLog symbols d front ∧ xs = front ++ tail := by
  constructor
  · intro e
    obtain ⟨⟨tag,r⟩,got,run⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨first,field,eq⟩ := (readLow_exact ..).mp got
    dsimp only at run
    split at run
    next cap =>
      obtain ⟨⟨ps,bits⟩,cs,result⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨bound,body,counts,rfl⟩ := counts_sound cs
      dsimp only at result
      split at result
      next two =>
        cases result
        obtain ⟨pad,len,split⟩ := byteTail_spec bits
        rw [split,← List.append_assoc,← List.append_assoc] at eq
        let raw := first ++ body ++ pad
        have e := congrArg List.length eq
        change (unpack xs).length = (raw ++ unpack (byteTail bits)).length at e
        rw [unpack_length,List.length_append,unpack_length] at e
        have aligned : raw.length % 8 = 0 := by omega
        refine ⟨pack raw, ⟨first,body,pad,?_,by simp,cap,bound,two,counts,len,?_⟩,?_⟩
        · simpa using field
        · rw [unpack_pack,align_already aligned]
        · apply unpack_injective
          rw [eq,unpack_append,unpack_pack,align_already aligned]
      next => contradiction
    next => contradiction
  · rintro ⟨front,spec,rfl⟩
    exact spec.read _

end RCompress.Zstd.FSE
