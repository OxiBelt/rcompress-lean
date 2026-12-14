import RCompress.Algorithms.SharedQuote
import RCompress.Formats.Deflate.TrainedFrames

namespace RCompress.Deflate.Cache
open LZ Training RCompress.Deflate.Dynamic

structure Pick where
  pre : List Token
  bytes : Nat
  custom : Option (Books × Wire.Bits)

def evaluate (f : Input) (pre : List Token) : Pick :=
  let b := book f
  let fields := header b
  let body := PrefixCode.PM.pathCost f.ll b.literals +
    PrefixCode.PM.pathCost f.dd b.distances + f.extra
  let n := (fields.length+body+10)/8
  if n < fixedBytes f then ⟨pre,n,some (b,fields)⟩
  else ⟨pre,fixedBytes f,none⟩

def offer (cache : Tail) (pre : List Token) : Pick := evaluate (extend cache pre) pre

def Pick.write (tail : List Token) (a : Pick) : Bytes :=
  let ts := a.pre++tail
  match a.custom with
  | none => Packed.block 64 ts
  | some (b,fields) => (Training.append 64 {} b (true::false::true::fields) ts).finish

variable {pre tail : List Token} {h x : Bytes}

theorem quote (ok : Expands limits h (pre++tail) x) :
    offer (capture tail) pre =
      if (Training.raw (pre++tail)).length < Packed.bytesFor (pre++tail) then
        ⟨pre,(Training.raw (pre++tail)).length,
          some (train (pre++tail),header (train (pre++tail)))⟩
      else ⟨pre,Packed.bytesFor (pre++tail),none⟩ := by
  let ts := pre++tail
  have fix : fixedBytes (full ts) = Packed.bytesFor ts := by
    rw [fixed,← serialized_size,← Packed.equal 64 (fixed_ready ok)]
    exact Packed.size _ (fixed_ready ok)
  rw [offer,equal]
  change (if dynamicBytes (full ts) < fixedBytes (full ts) then
      Pick.mk pre (dynamicBytes (full ts)) (some (book (full ts),header (book (full ts))))
    else ⟨pre,fixedBytes (full ts),none⟩) = _
  rw [dynamic ok,fix,train_eq]

theorem charge (ok : Expands limits h (pre++tail) x) :
    (offer (capture tail) pre).bytes =
      (Pick.write tail (offer (capture tail) pre)).length := by
  rw [quote ok]
  split
  next => rfl
  next => exact (Packed.size 64 (fixed_ready ok)).symm

end RCompress.Deflate.Cache
