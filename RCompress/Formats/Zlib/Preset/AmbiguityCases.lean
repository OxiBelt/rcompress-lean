import RCompress.Formats.Zlib.Preset.CatalogueDecoder

namespace RCompress.Zlib.Preset
open Wire LZ

namespace Catalogue
open Signature

variable {ds : List Bytes} {m : Header} {k : Nat} {src body out : Bytes}

theorem eligible (ok : m.Valid) (on : m.preset) (hit : Allowed ds k (m.bytes++body) out) :
    ∃ d ∈ ds, Zlib.decode (some d) k (m.bytes++body) = some out := by
  rcases possible.mp hit with bad|good
  · obtain ⟨_,_,falseID,_⟩ := presetExists ok on bad
    contradiction
  · exact good

theorem smallResult (ok : m.Valid) (on : m.preset) {x y : Bytes}
    (hx : Allowed ds k (m.bytes++body) x) (hy : Allowed ds k (m.bytes++body) y)
    (short : body.length < 11 ∨ k < 3) : x = y := by
  obtain ⟨d,_,a⟩ := eligible ok on hx
  obtain ⟨e,_,b⟩ := eligible ok on hy
  obtain ⟨_,_,eq,left⟩ := presetExists ok on a
  obtain ⟨_,_,eq',right⟩ := presetExists ok on b
  cases eq;cases eq'
  rw [right] at left
  have id := (Prod.mk.inj (Option.some.inj left)).1.symm
  have trivial : need m.window (body.length-8) k = 0 := by
    unfold need reach radius
    repeat' first | omega | split
  have same : Compatible m (body.length-8) k d e :=
    acceptable ok on id (by rw [trivial];simp [retain])
  rw [same body (by omega),b] at a
  exact (Option.some.inj a).symm

theorem lower (many : oracle ds k src = .ambiguous) :
    13 ≤ src.length ∧ 3 ≤ k := by
  cases h : Header.read src with
  | none => rw [badHeader ds k h] at many;contradiction
  | some pair =>
    obtain ⟨head,r⟩ := pair
    obtain ⟨valid,rfl⟩ := Header.read_iff.mp h
    cases on : head.preset with
    | false =>
      rw [unseeded ds k valid on] at many
      cases e : Zlib.decode none k (head.bytes++r) <;> simp [Answer.add,e] at many
    | true =>
      have cert := correct ds k (head.bytes++r)
      rw [many] at cert
      obtain ⟨x,y,a,b,ne⟩ := cert
      have large := mt (smallResult valid on a b) ne
      simp only [List.length_append,Header.bytes,List.length_cons,List.length_nil]
      omega

theorem sharp {m : Header} (ok : m.Valid) (on : m.preset) :
    ∃ src, src.length = 13 ∧
      oracle [[1,2,1],[2,0,2]] 3 src = .ambiguous := by
  obtain ⟨file,len,left,right⟩ := Preset.ambiguous ok on
  refine ⟨file,len,Answer.unique (correct _ _ _) ?_⟩
  exact ⟨[1,2,1],[2,0,2],possible.mpr (.inr ⟨_,List.mem_cons_self,left⟩),
    possible.mpr (.inr ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,right⟩),by decide⟩

end Catalogue

end RCompress.Zlib.Preset
