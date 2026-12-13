import RCompress.Formats.Zstd.FSE.PackedComplete
import RCompress.Formats.Zstd.FSE.LiveRead

namespace RCompress.Zstd.FSE.Fields
open Wire
open Compact (Entries entries)

def room (slots : Option Nat) (size : Nat) := slots.all fun k => decide (size ≤ k)

def readTable (maxLog : Nat) (slots : Option Nat) (xs : Bytes) : Option (Table × Bytes) := do
  let (v,c) ← (FieldCursor.begin xs).read 4
  let l := v+5
  if l ≤ maxLog then
    let (n,es,r) ← loop (2^l) 0 [] c
    if room slots n && 2 ≤ es.length then some (Compact.fused l es,r.rest)
    else none
  else none

variable {slots : Option Nat} {maxLog cap : Nat} {d : Description} {xs tail : Bytes} {t : Table}

theorem parsed (hit : readTable maxLog slots xs = some (t,tail)) :
    ∃ cap d front, (slots = none ∨ slots = some cap) ∧
      DescriptionSpec maxLog cap d front ∧ xs = front ++ tail ∧ t = build d.log d.weights := by
  obtain ⟨⟨v,c⟩,field,more⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨range,form⟩ := FieldCursor.form field
  change unpack xs = _ at form
  dsimp only at more;split at more
  next log =>
    obtain ⟨⟨n,es,r⟩,run,last⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨ps,word,counts,eq,rfl,rfl⟩ := sound run
    have multi : (entries 0 ps).length = (ps.filter (· != 0)).length := Compact.activeCount ps
    simp only [List.reverse_nil,List.nil_append,Nat.zero_add,multi,
      Bool.and_eq_true,decide_eq_true_eq] at last
    split at last
    next good =>
      cases last
      let pad := r.word.bits
      let raw := low 4 v ++ word ++ pad
      rw [eq,FieldCursor.stream,← List.append_assoc,← List.append_assoc] at form
      change unpack xs = raw ++ unpack r.rest at form
      have len := congrArg List.length form
      rw [unpack_length,List.length_append,unpack_length] at len
      have aligned : raw.length%8 = 0 := by omega
      obtain ⟨k,eligible,valid⟩ : ∃ k, (slots = none ∨ slots = some k) ∧ ps.length ≤ k := by
        cases slots with
        | none => exact ⟨_,.inl rfl,Nat.le_refl _⟩
        | some k => exact ⟨_,.inr rfl,of_decide_eq_true good.1⟩
      refine ⟨k,⟨v+5,ps⟩,pack raw,eligible,
        ⟨_,_,pad,field_iff.mpr ⟨?_,rfl⟩,by simp,log,valid,good.2,counts,?_,?_⟩,?_,?_⟩
      · simpa using range
      · have := r.short;unfold pad;rw [Reservoir.bits,low_length];omega
      · rw [unpack_pack,align_already aligned];rfl
      · apply unpack_injective;rw [form,unpack_append,unpack_pack,align_already aligned]
      · exact Compact.fusedBuild (by omega) counts.fits good.2
    next => contradiction
  next => contradiction

theorem emits (eligible : slots = none ∨ slots = some cap)
    (ok : DescriptionSpec maxLog cap d xs) (tail : Bytes) :
    readTable maxLog slots (xs++tail) = some (build d.log d.weights,tail) := by
  obtain ⟨head,body,pad,header,lo,hi,size,active,word,short,input⟩ := ok
  have field : readLow 4 (FieldCursor.begin (xs++tail)).stream =
      some (d.log-5,body ++ (pad ++ unpack tail)) := by
    apply (readLow_exact ..).mpr
    refine ⟨head,header,?_⟩
    change unpack (xs++tail) = _
    rw [unpack_append,input];simp only [List.append_assoc]
  obtain ⟨c,first,eq⟩ := FieldCursor.get field
  obtain ⟨r,parsed,rest⟩ := complete word eq 0 []
  have endAt := r.trim
  rw [rest,byteTail_append short] at endAt
  have fit : room slots d.weights.length = true := by
    rcases eligible with rfl | rfl
    · rfl
    · exact decide_eq_true size
  have len : 2 ≤ (entries 0 d.weights).length := by rw [Compact.activeCount];exact active
  simp only [readTable,first,Option.bind_eq_bind,Option.bind_some,Nat.sub_add_cancel lo,
    hi,↓reduceIte,parsed,List.reverse_nil,List.nil_append,Nat.zero_add,fit,
    decide_eq_true len,Bool.and_self,← endAt,Compact.fusedBuild (by omega) word.fits active]

end RCompress.Zstd.FSE.Fields
