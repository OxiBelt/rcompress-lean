import RCompress.Formats.Zlib.DirectHeader
import RCompress.Core.Residuals

namespace RCompress.Zlib.Opening.Direct
open Wire

/-- Each pending state is reached without consuming any payload. -/
def prior (id : Bytes) : Phase → Bytes
  | .first => []
  | .flags e => [lead e]
  | .identifier e i => [lead e,flagByte e true] ++ id.take i.val

def continuation (id : Bytes) : Phase → Bytes
  | .first => [lead 0,flagByte 0 false]
  | .flags e => [flagByte e false]
  | .identifier _ i => id.drop i.val

def signal : Phase → Settings
  | .first => ⟨0,false⟩
  | .flags e => ⟨e,false⟩
  | .identifier e _ => ⟨e,true⟩

variable {id : Bytes} {e f : Fin 8} {j : Fin 4} {s : Settings} {bs tail : Bytes}

theorem partialID (size : id.length = 4) (e : Fin 8) (i : Nat) (lt : i < 4) :
    (reader (some id)).feed (needID e 0) (id.take i) = (.need (.identifier e ⟨i,lt⟩),[]) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have inRange : i < id.length := by omega
    rw [List.take_succ_eq_append_getElem inRange,Scanner.resume,ih (by omega)]
    dsimp only
    rw [List.nil_append,Scanner.need_cons]
    have matchByte :
        (reader (some id)).next (.identifier e ⟨i,by omega⟩) id[i] = needID e (i+1) := by
      simp [reader,List.getElem?_eq_getElem inRange]
    rw [matchByte,needID,dite_eq_left lt];rfl

theorem reaches (size : id.length = 4) (a : Phase) :
    (reader (some id)).feed (reader (some id)).start (prior id a) = (.need a,[]) := by
  cases a with
  | first => rfl
  | flags e =>
    change (reader (some id)).feed (cmf (lead e)) [] = _
    rw [cmf_lead];rfl
  | identifier e i =>
    change (reader (some id)).feed (cmf (lead e)) (flagByte e true :: id.take i.val) = _
    rw [cmf_lead,Scanner.need_cons]
    change (reader (some id)).feed (checkFlag _ e _) _ = _
    rw [atFlags]
    exact partialID size e i.val i.isLt

theorem readsID (size : id.length = 4) :
    (reader (some id)).fromState (.need (.identifier e j)) bs = some (s,tail) ↔
      s = ⟨e,true⟩ ∧ bs = id.drop j.val ++ tail := by
  have eq := readID (s := s) (rest := tail) size e j.val bs
  rwa [needID,dite_eq_left j.isLt] at eq

theorem acceptsFlag (id : Option Bytes) (e : Fin 8) :
    (reader id).fromState (.need (.flags e)) [flagByte e false] =
      some (⟨e,false⟩,[]) := by
  change (reader id).fromState (checkFlag _ e _) [] = _
  rw [atFlags];rfl

theorem completed (size : id.length = 4) (a : Phase) :
    (reader (some id)).fromState (.need a) (continuation id a) = some (signal a,[]) := by
  cases a with
  | first =>
    change (reader (some id)).fromState (cmf (lead 0)) [flagByte 0 false] = _
    rw [cmf_lead];exact acceptsFlag ..
  | flags => exact acceptsFlag ..
  | identifier => exact (readsID size).mpr ⟨rfl,by simp [continuation]⟩

theorem no_bare (size : id.length = 4)
    (hit : (reader (some id)).fromState (.need (.identifier e j)) bs =
      some (⟨f,false⟩,tail)) : False := by
  have := ((readsID size).mp hit).1
  cases this

theorem exponent (id : Option Bytes) (b : UInt8)
    (hit : (reader id).fromState (.need (.flags e)) [b] = some (⟨f,false⟩,[])) : e = f := by
  change (reader id).fromState (checkFlag _ e b) [] = _ at hit
  rw [checkFlag] at hit
  cases ok : Header.read [lead e,b] with
  | none => rw [ok] at hit;contradiction
  | some v =>
    obtain ⟨h,r⟩ := v
    obtain ⟨valid,raw⟩ := Header.read_iff.mp ok
    have cmf : lead e = UInt8.ofNat (16*h.info+8) :=
      (List.cons.inj raw).1
    have eq := congrArg UInt8.toNat cmf
    have le := valid.1
    rw [lead_ok,UInt8.toNat_ofNat',Nat.mod_eq_of_lt (by omega)] at eq
    rw [ok] at hit;dsimp only at hit
    unfold enter at hit
    split at hit
    · cases id <;> contradiction
    next =>
      rw [Scanner.accept_eq] at hit
      have same := congrArg Settings.exponent (Prod.mk.inj (Option.some.inj hit)).1
      change (settings h).exponent = f at same
      rw [← same];apply Fin.ext
      simp only [settings,Nat.mod_eq_of_lt (by omega : h.info < 8)]
      omega

end RCompress.Zlib.Opening.Direct
