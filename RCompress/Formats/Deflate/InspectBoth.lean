import RCompress.Formats.Deflate.InspectTokens

namespace RCompress.Deflate.Inspect
open LZ LZ.Demand

structure Data where
  length : Nat
  crc : Nat
  adler : Nat
  deriving Repr, BEq, DecidableEq

def data (xs : Bytes) : Data := ⟨xs.length,CRC.digest xs,Adler.digest xs⟩

def project (s : Summary Duo) : Data :=
  let (n,c,a) := s.project
  ⟨n,c,a⟩

def raw (rule : Dynamic.Rule) (refill w : Nat) (h : Bytes) (k : Nat) (bs : Bytes) :=
  (read (bothUpdates crcOps (Adler.emitter false)) (bothModes reflected paired)
    (CRC.init,Adler.start) rule refill w h k bs).map fun (v,r) => (project v,r)

theorem raw_eq (rule : Dynamic.Rule) (refill w : Nat) (h : Bytes) (k : Nat) (bs : Bytes) :
    raw rule refill w h k bs =
      (readStream rule w h k bs).map (fun (xs,rest) => (data xs,rest)) := by
  have e := read_eq (pairRule crcRule (Adler.verified false))
    (pairValid (reflected_ok CRC.init) paired_ok) rule refill w h k bs
  change read _ _ (CRC.init,Adler.start) _ _ _ _ _ _ =
    (readStream rule w h k bs).map (fun (xs,r) => (meaning combined h xs,r)) at e
  simp only [raw,e,Option.map_map,Function.comp_def,project,Demand.project]
  rfl

variable {rule : Dynamic.Rule} {refill w k : Nat} {h bs tail field : Bytes} {result : Data}

theorem raw_iff :
    raw rule refill w h k bs = some (result,tail) ↔
    ∃ xs front, Stream rule w h xs front ∧ bs = front++tail ∧ xs.length ≤ k ∧ data xs = result := by
  rw [raw_eq,Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨xs,r⟩,hit,eq⟩
    cases eq
    obtain ⟨le,front,ok,rfl⟩ := stream_iff.mp hit
    exact ⟨_,_,ok,rfl,le,rfl⟩
  · rintro ⟨xs,front,ok,rfl,le,rfl⟩
    exact ⟨(xs,tail),stream_iff.mpr ⟨le,_,ok,rfl⟩,rfl⟩

/-- Preserve the exact payload bytes, including ignored high bits. -/
def payload (rule : Dynamic.Rule) (refill w : Nat) (h : Bytes) (k : Nat) (bs : Bytes) :=
  (raw rule refill w h k bs).map fun (v,rest) => (v,bs.take (bs.length-rest.length),rest)

theorem payload_iff :
    payload rule refill w h k bs = some (result,field,tail) ↔
    bs = field++tail ∧ ∃ xs, Stream rule w h xs field ∧ xs.length ≤ k ∧ data xs = result := by
  rw [payload,Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨v,r⟩,hit,eq⟩
    obtain ⟨xs,front,ok,rfl,le,rfl⟩ := raw_iff.mp hit
    simp only [List.length_append,Nat.add_sub_cancel,List.take_left] at eq
    cases eq
    exact ⟨rfl,_,ok,le,rfl⟩
  · rintro ⟨rfl,xs,ok,le,rfl⟩
    refine ⟨(data xs,tail),raw_iff.mpr ⟨_,_,ok,rfl,le,rfl⟩,?_⟩
    simp

end RCompress.Deflate.Inspect
