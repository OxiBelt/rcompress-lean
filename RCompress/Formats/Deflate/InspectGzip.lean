import RCompress.Formats.Deflate.InspectBoth
import RCompress.Formats.Gzip.Member

namespace RCompress.Deflate.Inspect
open Wire

structure Part (α : Type) where
  header : α
  info : Data
  payload : Bytes
  deriving Repr, BEq

def trailer (v : Data) := little 4 v.crc ++ little 4 (v.length%2^32)

def member (refill k : Nat) (bs : Bytes) : Option (Part Gzip.Header × Bytes) := do
  let (h,r) ← Gzip.readHeader bs
  let (v,body,r) ← payload .complete refill 32768 [] k r
  let (c,r) ← readLittle 4 r
  let (n,t) ← readLittle 4 r
  if c = v.crc ∧ n = v.length%2^32 then return (⟨h,v,body⟩,t) else none

variable {h : Gzip.Header} {bs body tail xs : Bytes} {v : Data} {k refill : Nat}

theorem member_iff :
    member refill k bs = some (⟨h,v,body⟩,tail) ↔
      h.Valid ∧ bs = h.bytes ++ body ++ trailer v ++ tail ∧
      ∃ xs, Stream .complete 32768 [] xs body ∧ xs.length ≤ k ∧ data xs = v := by
  constructor
  · intro hit
    simp only [member,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
      Gzip.read_iff,payload_iff,readLittle_iff] at hit
    obtain ⟨_,_,⟨valid,rfl⟩,_,_,_,⟨rfl,xs,wire,limit,rfl⟩,_,_,⟨_,rfl⟩,
      _,_,⟨_,rfl⟩,last⟩ := hit
    split at last
    next good =>
      cases last
      obtain ⟨rfl,rfl⟩ := good
      exact ⟨valid,by simp [trailer],_,wire,limit,rfl⟩
    next => contradiction
  · rintro ⟨valid,rfl,xs,wire,limit,rfl⟩
    have a (r : Bytes) := (Gzip.read_iff (h := h) (xs := h.bytes++r) (rest := r)).mpr ⟨valid,rfl⟩
    have b (r : Bytes) := (payload_iff (rule := .complete) (refill := refill) (w := 32768)
      (h := []) (k := k) (bs := body++r) (field := body) (tail := r) (result := data xs)).mpr
      ⟨rfl,_,wire,limit,rfl⟩
    have crc : (data xs).crc < 2^(8*4) := CRC.bound xs
    have size : (data xs).length%2^32 < 2^(8*4) := Nat.mod_lt _ (by decide : 0 < 2^32)
    simp [member,trailer,a,b,readLittle_emit crc,readLittle_emit size]

theorem fromMember (valid : Gzip.Member xs bs) (le : xs.length ≤ k)
    (refill : Nat) (tail : Bytes) :
    ∃ h body, member refill k (bs++tail) = some (⟨h,data xs,body⟩,tail) := by
  cases valid with
  | @data h head raw crc size opening deflated sum len =>
    obtain ⟨good,rfl⟩ := Gzip.header_shape.mp opening
    obtain ⟨_,rfl⟩ := leField_iff.mp sum
    obtain ⟨_,rfl⟩ := leField_iff.mp len
    exact ⟨h,raw,member_iff.mpr ⟨good,by simp [trailer,data,Gzip.isize],_,deflated,le,rfl⟩⟩

theorem emit (valid : h.Valid) (wire : Stream .complete 32768 [] xs body) :
    Gzip.Member xs (h.bytes ++ body ++ trailer (data xs)) := by
  have e := Gzip.wrap_spec valid wire
  simpa [Gzip.wrap,CRC.digest4_eq,trailer,data,Gzip.isize] using e

end RCompress.Deflate.Inspect
