import RCompress.Formats.Zstd.Reverse.LowerBuilder

namespace RCompress.Zstd.Backward.Short
open LZ RCompress.Zstd.Backward.Cost

def finish (q : Cube) : Link → List Tagged
  | .same => []
  | .firstPair => item (q.first.getD 0) 1 :: seed q.second q.third
  | .lastPair => item (q.second.getD 0) 2 :: seed q.first q.third
  | .minus => item (q.third.getD 0) 3 :: seed q.first q.second

def Bound (q : Cube) : Link → Prop
  | .same => q = Backward.any
  | .firstPair => q.first.isSome
  | .lastPair => q.second.isSome
  | .minus => q.third.isSome

variable {q : Cube} {k : Link}

theorem result (ok : Bound q k) :
    compile (finish q k) = some (q,normalize q k) := by
  obtain ⟨x,y,z⟩ := q
  cases k with
  | same =>
    change Cube.mk x y z = Backward.any at ok
    rw [ok];rfl
  | firstPair =>
    obtain ⟨v,rfl⟩ := Option.isSome_iff_exists.mp (show x.isSome from ok)
    rw [finish,item,compile,advance,earlier,seed_ok];rfl
  | lastPair =>
    obtain ⟨v,rfl⟩ := Option.isSome_iff_exists.mp (show y.isSome from ok)
    rw [finish,item,compile,advance,earlier,seed_ok];rfl
  | minus =>
    obtain ⟨v,rfl⟩ := Option.isSome_iff_exists.mp (show z.isSome from ok)
    rw [finish,item,compile,advance,earlier,seed_ok];rfl

theorem priced (ok : Bound q k) : Uses (finish q k) (slots q) 0 := by
  have eq (x : Option Nat) (h : x.isSome) : bit x = 1 := by simp [bit,h]
  cases k with
  | same =>
    rw [show q = Backward.any from ok]
    simp [finish,Uses,copies,slots,bit,Backward.any,span,adequate]
  | firstPair =>
    rw [finish,slots,eq q.first ok,show 1+bit q.second+bit q.third = bit q.second+bit q.third+1 by omega]
    exact cons _ _ (cost ..)
  | lastPair =>
    rw [finish,slots,eq q.second ok,show bit q.first+1+bit q.third = bit q.first+bit q.third+1 by omega]
    exact cons _ _ (cost ..)
  | minus =>
    rw [finish,slots,eq q.third ok]
    exact cons _ _ (cost ..)

theorem supported {p : Nat → Prop} (fields : q.Inside p) (ok : Bound q k) :
    Construct.allowed p (finish q k) := by
  have given {a : Option Nat} (member : InField p a) (h : a.isSome) :
      p (a.getD 0) := by
    obtain ⟨x,rfl⟩ := Option.isSome_iff_exists.mp h
    exact member x rfl
  obtain ⟨a,b,c⟩ := fields
  cases k with
  | same => exact fun _ h => by contradiction
  | firstPair => exact List.forall_mem_cons.mpr ⟨given a ok,scope b c⟩
  | lastPair => exact List.forall_mem_cons.mpr ⟨given b ok,scope a c⟩
  | minus => exact List.forall_mem_cons.mpr ⟨given c ok,scope a b⟩

theorem unify (q : Cube) (k : Link) {ts : List Tagged} (ok : compile ts = some (q,k)) :
    compile ((.lit 0,0)::ts) = some (q,.same) := by
  rw [compile,advance,ok]
  simp [earlier,expand,annotate,pack,normalize,derive]

end RCompress.Zstd.Backward.Short
