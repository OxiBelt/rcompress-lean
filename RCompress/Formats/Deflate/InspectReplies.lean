import RCompress.Formats.Deflate.InspectZlib

namespace RCompress.Deflate.Inspect

def shown {α : Type} (r : Part α × Bytes) := (r.1.info,r.2)

def observe (r : Bytes × Bytes) := (data r.1,r.2)

theorem member_eq (refill k : Nat) (bs : Bytes) :
    (member refill k bs).map shown = (Gzip.readMember k bs).map observe := by
  apply Option.ext
  intro result
  rw [Option.map_eq_some_iff,Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨⟨h,d,raw⟩,rest⟩,got,rfl⟩
    obtain ⟨valid,rfl,xs,wire,le,rfl⟩ := member_iff.mp got
    exact ⟨(xs,rest),Gzip.member_iff.mpr ⟨le,_,emit valid wire,rfl⟩,rfl⟩
  · rintro ⟨⟨xs,rest⟩,got,rfl⟩
    obtain ⟨le,front,ok,rfl⟩ := Gzip.member_iff.mp got
    obtain ⟨h,body,hit⟩ := fromMember ok le refill rest
    exact ⟨_,hit,rfl⟩

theorem zlib_eq (supplied : Option Bytes) (refill k : Nat) (bs : Bytes) :
    (zlib supplied refill k bs).map shown = (Zlib.read supplied k bs).map observe := by
  apply Option.ext
  intro result
  rw [Option.map_eq_some_iff,Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨⟨h,d,raw⟩,rest⟩,got,rfl⟩
    obtain ⟨valid,seed,rfl,xs,wire,le,rfl⟩ := zlib_iff.mp got
    exact ⟨(xs,rest),Zlib.read_iff.mpr ⟨le,_,emitZlib valid seed wire,rfl⟩,rfl⟩
  · rintro ⟨⟨xs,rest⟩,got,rfl⟩
    obtain ⟨le,front,ok,rfl⟩ := Zlib.read_iff.mp got
    obtain ⟨h,body,hit⟩ := fromZlib ok le refill rest
    exact ⟨_,hit,rfl⟩

def strict (seen : Option (Data × Bytes)) := do
  let (info,tail) ← seen
  if tail = [] then some info else none

theorem raw_file (refill k : Nat) (bs : Bytes) :
    strict (raw .complete refill 32768 [] k bs) = (inflate k bs).map data := by
  rw [raw_eq,inflate]
  cases readStream .complete 32768 [] k bs with
  | none => rfl
  | some pair =>
    obtain ⟨x,_|a⟩ := pair <;> rfl

theorem zlib_file (supplied : Option Bytes) (refill k : Nat) (bs : Bytes) :
    strict ((zlib supplied refill k bs).map shown) = (Zlib.decode supplied k bs).map data := by
  rw [zlib_eq,Zlib.decode]
  cases Zlib.read supplied k bs with
  | none => rfl
  | some pair =>
    obtain ⟨x,_|a⟩ := pair <;> rfl

end RCompress.Deflate.Inspect
