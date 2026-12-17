import RCompress.Algorithms.Reservation.GrowingPackets

namespace RCompress.Brotli.Growth
open RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open Rolling Wire

def decode (q : Settings) (ctx : ContextTables) (src : Sources) (ext : Bool)
    (parts : List Bytes) : Option Bytes :=
  (consume q ctx src ext (fun a x => a ++ x) (#[] : LZ.Buffer) parts).map Array.toList

def count (q : Settings) (ctx : ContextTables) (src : Sources) (ext : Bool)
    (parts : List Bytes) : Option Nat :=
  consume q ctx src ext (fun a x => a + x.size) 0 parts

theorem same (q : Settings) (ctx : ContextTables) (src : Sources) (ext : Bool)
    (parts : List Bytes) :
    Resume.decode ctx src ext q.limit parts.flatten =
      Brotli.decode ctx src ext q.limit parts.flatten := by
  apply Option.ext
  intro xs
  rw [Resume.decode_iff,Brotli.decode_iff]

theorem decodeEq (q : Settings) (ctx : ContextTables) (src : Sources) (ext : Bool)
    (parts : List Bytes) :
    Growth.decode q ctx src ext parts = Brotli.decode ctx src ext q.limit parts.flatten := by
  have law : Extends List.toArray (fun (a : LZ.Buffer) x => a ++ x) := by
    intro sent x
    simp
  rw [Growth.decode,← same q ctx src ext parts]
  have result := consumer law q ctx src ext parts
  rw [result]
  cases Resume.decode ctx src ext q.limit parts.flatten <;> simp

theorem accepted (q : Settings) (ctx : ContextTables) (src : Sources) (ext : Bool)
    (parts : List Bytes) (xs : Bytes) :
    Growth.decode q ctx src ext parts = some xs ↔
      xs.length ≤ q.limit ∧ Brotli.Stream ctx src ext parts.flatten xs := by
  rw [decodeEq,Brotli.decode_iff]

theorem countEq (q : Settings) (ctx : ContextTables) (src : Sources) (ext : Bool)
    (parts : List Bytes) :
    Growth.count q ctx src ext parts = (Growth.decode q ctx src ext parts).map List.length := by
  have law : Extends List.length (fun a x => a + x.size) := by intro sent x;simp
  rw [decodeEq,← same q ctx src ext parts]
  exact consumer law q ctx src ext parts

theorem scheduleIndependent (a b : Strategy) (limit : Nat) (ctx : ContextTables)
    (src : Sources) (ext : Bool) {ps qs : List Bytes} (eq : ps.flatten = qs.flatten) :
    Growth.decode ⟨a,limit⟩ ctx src ext ps = Growth.decode ⟨b,limit⟩ ctx src ext qs := by
  rw [decodeEq,decodeEq,eq]

theorem badEnd (q : Settings) (ctx : ContextTables) (src : Sources) (ext : Bool) :
    Growth.decode q ctx src ext [[255]] = none := by
  rw [decodeEq,List.flatten_singleton,badFill]

theorem recover {ctx : ContextTables} {src : Sources} {ext : Bool}
    {wire xs : Bytes} (valid : Brotli.Stream ctx src ext wire xs)
    (q : Settings) (parts : List Bytes) (eq : parts.flatten = wire) :
    Growth.decode q ctx src ext parts = if xs.length ≤ q.limit then some xs else none := by
  rw [decodeEq,eq]
  split
  next fit => exact Brotli.decode_iff.mpr ⟨fit,valid⟩
  next low =>
    cases out : Brotli.decode ctx src ext q.limit wire with
    | none => rfl
    | some ys =>
      obtain ⟨size,legal⟩ := Brotli.decode_iff.mp out
      have one : Brotli.decode ctx src ext xs.length wire = some ys :=
        Brotli.decode_iff.mpr ⟨by omega,legal⟩
      have two : Brotli.decode ctx src ext xs.length wire = some xs :=
        Brotli.decode_iff.mpr ⟨Nat.le_refl _,valid⟩
      cases Option.some.inj (one.symm.trans two)
      exact False.elim (low size)

end RCompress.Brotli.Growth
