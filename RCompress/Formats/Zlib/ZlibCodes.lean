import RCompress.Formats.Zlib.FlagAliases

namespace RCompress.Zlib.Opening.Direct
open Wire

theorem flag_index (e : Fin 8) : numbering.rank (.flags e) = e.val+1 := rfl

theorem slot_index (e : Fin 8) (i : Fin 4) :
    numbering.rank (.identifier e i) = 9+e.val+8*i.val := by
  change 8+(e.val+8*i.val)+1 = _
  omega

def packedFlags (id : Option Bytes) : Scanner Phase Settings where
  start := .need .first
  next s b := match s with
    | .flags e => compactFlag id e b
    | _ => (reader id).next s b

theorem packed_eq (id : Option Bytes) : packedFlags id = reader id := by
  have step : (packedFlags id).next = (reader id).next := by
    funext s b
    cases s with
    | flags e => exact compact_eq id e b
    | _ => rfl
  exact congrArg (Scanner.mk (reader id).start) step

def checkpoint (s : Phase) : BitVec 6 := BitVec.ofNat 6 (numbering.rank s)
def recover (x : BitVec 6) : Option Phase :=
  if x.toNat < 41 then some (numbering.unrank x.toNat) else none

theorem decode (s : Phase) : recover (checkpoint s) = some s := by
  rw [recover,checkpoint,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (sufficient _),
    ite_eq_left (show numbering.rank s < 41 from numbering.bound s),numbering.decode]

theorem no_five {σ : Type} (d : Bytes) (p : Scanner σ Settings)
    (sameRead : p.read = (Opening.scanner (some d)).read)
    (f : σ → BitVec 5) (inj : ∀ a b, f a = f b → a = b) : False := by
  have h := necessary d p sameRead 32 (fun x => (f x).toNat)
    (fun a b eq => inj a b (BitVec.eq_of_toNat_eq eq)) (fun x => (f x).isLt)
  omega

namespace Bare

def checkpoint (s : State) : BitVec 4 := BitVec.ofNat 4 (numbering.rank s)
def recover (x : BitVec 4) : Option State :=
  if x.toNat < 9 then some (numbering.unrank x.toNat) else none

theorem decode (s : State) : recover (checkpoint s) = some s := by
  rw [recover,checkpoint,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (sufficient _),
    ite_eq_left (show numbering.rank s < 9 from numbering.bound s),numbering.decode]

theorem no_three {σ : Type} (p : Scanner σ Settings) (sameRead : p.read = (Opening.scanner none).read)
    (f : σ → BitVec 3) (inj : ∀ a b, f a = f b → a = b) : False := by
  have h := necessary p sameRead 8 (fun x => (f x).toNat)
    (fun a b eq => inj a b (BitVec.eq_of_toNat_eq eq)) (fun x => (f x).isLt)
  omega

end Bare
end RCompress.Zlib.Opening.Direct
