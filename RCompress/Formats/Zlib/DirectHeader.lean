import RCompress.Formats.Zlib.DirectId

namespace RCompress.Zlib.Opening.Direct
open Wire

def mode (id : Option Bytes) (a b : UInt8) : Gate Phase Settings :=
  match Header.read [a,b] with
  | none => .reject
  | some (h,_) => enter id (settings h)

theorem reconstructed (a : UInt8) (ok : a.toNat%16 = 8 ∧ a.toNat/16 ≤ 7) :
    lead ⟨a.toNat/16,by omega⟩ = a := by
  simp [lead,show 16*(a.toNat/16)+8 = a.toNat by omega]

theorem first_two (id : Option Bytes) (a b : UInt8) (xs : Bytes) :
    (reader id).read (a::b::xs) = (reader id).fromState (mode id a b) xs := by
  change (reader id).fromState (cmf a) (b::xs) = _
  rw [cmf]
  split
  next ok =>
    rw [Scanner.need_eq]
    change (reader id).fromState (checkFlag id ⟨a.toNat/16,by omega⟩ b) xs = _
    rw [checkFlag,reconstructed a ok,mode]
    cases Header.read [a,b] <;> rfl
  next bad =>
    have miss : Header.read [a,b] = none := by simp [Header.read];intros;omega
    rw [mode,miss,Scanner.reject_eq]
    exact (Scanner.reject_eq ..).symm

theorem same (d : Option Bytes) : (scanner d).read = (Opening.scanner d).read := by
  funext input
  rw [Opening.scanner,Scanner.read_bind,base,Scanner.read_fixed]
  cases input with
  | nil => rfl
  | cons a input =>
    cases input with
    | nil =>
      change (reader (d.map fun v => big 4 (Adler.checksum v))).fromState (cmf a) [] = none
      rw [cmf];split <;> rfl
    | cons b xs =>
      rw [scanner,first_two,mode]
      have cut : (a::b::xs).take 2 = [a,b] := rfl
      rw [ite_eq_left (by simp : 2 ≤ (a::b::xs).length),cut]
      cases hit : Header.read [a,b] with
      | none => exact Scanner.reject_eq ..
      | some val =>
        obtain ⟨h,r⟩ := val
        exact enter_eq d (settings h) xs

theorem lead_ok (e : Fin 8) : (lead e).toNat = 16*e.val+8 := by
  have := e.isLt
  rw [lead,UInt8.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]

theorem cmf_lead (e : Fin 8) : cmf (lead e) = .need (.flags e) := by
  have := e.isLt
  rw [cmf]
  split
  next => congr;rw [lead_ok];omega
  next bad => rw [lead_ok] at bad;omega

def sample (e : Fin 8) (preset : Bool) : Header :=
  let x := 256*(16*e.val+8)+32*preset.toNat
  ⟨e.val,0,preset,(31-x%31)%31⟩

theorem valid (e : Fin 8) (preset : Bool) : (sample e preset).Valid := by
  have := e.isLt
  cases preset <;> simp [sample,Header.Valid,Header.cmf,Header.flags] <;> omega

theorem chosen (e : Fin 8) (preset : Bool) : settings (sample e preset) = ⟨e,preset⟩ := by
  simp [sample,settings,Nat.mod_eq_of_lt e.isLt]

def flagByte (e : Fin 8) (preset : Bool) := UInt8.ofNat (sample e preset).flags

theorem atFlags (e : Fin 8) (preset : Bool) (id : Option Bytes) :
    checkFlag id e (flagByte e preset) = enter id ⟨e,preset⟩ := by
  have eq : Header.read [lead e,flagByte e preset] = some (sample e preset,[]) :=
    Header.read_iff.mpr ⟨valid ..,rfl⟩
  simp only [checkFlag,eq,chosen]

end RCompress.Zlib.Opening.Direct
