import RCompress.Formats.Deflate.RepackExact

namespace RCompress.Deflate.Repack
open Wire LZ LZ.Demand Context Inspect

def reserve (k : Nat) (bs : Bytes) :=
  let n := bs.length-k
  (bs.take n,bs.drop n)

theorem cut {t : Bytes} {k : Nat} (le : t.length = k) (b : Bytes) :
    reserve k (b++t) = (b,t) := by
  simp only [reserve,List.length_append,le,Nat.add_sub_cancel,List.take_left,List.drop_left]

theorem concat (k : Nat) (bs : Bytes) : (reserve k bs).1 ++ (reserve k bs).2 = bs :=
  List.take_append_drop ..

def check (refill w : Nat) (h : Bytes) (k : Nat) (body : Bytes) := do
  let ts ← tokens refill body
  let z ← forward (Fused.policy w) (bothUpdates crcOps (Adler.emitter false))
    (bothModes reflected paired) (CRC.init,Adler.start) h k ts
  return (ts,Inspect.project z)

variable {w k refill : Nat} {h body : Bytes} {v : Data} {ts : List Token}

theorem check_iff :
    check refill w h k body = some (ts,v) ↔
      Spells .complete body ts ∧ ∃ xs, Stream .complete w h xs body ∧ xs.length ≤ k ∧ data xs = v := by
  have eq (ts : List Token) := Inspect.expand
    (pairRule crcRule (Adler.verified false)) (pairValid (reflected_ok CRC.init) paired_ok) w h k ts
  change ∀ ts : List Token, forward _ _ _ (CRC.init,Adler.start) _ _ ts =
    (Live.expand _ _ _ _ ts).map (meaning combined h) at eq
  simp only [check,eq,Option.bind_eq_bind,Option.bind_eq_some_iff,tokens_iff,Option.map_eq_some_iff,
    Live.expand_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq]
  have info (xs : Bytes) : Inspect.project (meaning combined h xs) = data xs := by
    simp only [Inspect.project,Demand.project,data]
  constructor
  · rintro ⟨t,form,z,⟨x,⟨real,le⟩,rfl⟩,rfl,rfl⟩
    exact ⟨form,_,form.output.mpr real,le,(info x).symm⟩
  · rintro ⟨form,x,ok,le,rfl⟩
    exact ⟨_,form,_,⟨_,⟨form.output.mp ok,le⟩,rfl⟩,rfl,info x⟩

def toZlib (refill k level : Nat) (bs : Bytes) := do
  let (_,r) ← Gzip.readHeader bs
  let (raw,t) := reserve 8 r
  let (ts,v) ← check refill 32768 [] k raw
  if t = trailer v then some (zFrame level v raw ts) else none

def toGzip (supplied : Option Bytes) (refill k : Nat) (bs : Bytes) := do
  let (head,r) ← Zlib.Header.read bs
  let (h,r) ← Zlib.readSeed supplied head.preset r
  let (raw,t) := reserve 4 r
  let (ts,v) ← check refill head.window h k raw
  if t = big 4 v.adler ∧ (Credit.bill ts).seed = 0 then some (gFrame v raw) else none

end RCompress.Deflate.Repack
