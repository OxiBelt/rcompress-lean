import RCompress.Formats.Deflate.CreditWire
import RCompress.Formats.Zlib

namespace RCompress.Deflate.Context

def size (i : Nat) := 2^(8+i)

def choose (reach : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => if reach ≤ size i then choose reach i else i+1

theorem room {d j : Nat} (fits : d ≤ size j) :
    choose d j ≤ j ∧ d ≤ size (choose d j) := by
  induction j with
  | zero => exact ⟨Nat.le_refl _,fits⟩
  | succ j ih =>
    rw [choose];split
    next small => exact ⟨Nat.le_succ_of_le (ih small).1,(ih small).2⟩
    next => exact ⟨Nat.le_refl _,fits⟩

theorem minimum {d i : Nat} (fits : d ≤ size i) (j : Nat) : choose d j ≤ i := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    rw [choose];split
    next => exact ih
    next high =>
      apply Nat.lt_of_not_ge
      intro low
      have le : size i ≤ size j :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.add_le_add_left low 8)
      exact high (Nat.le_trans fits le)

def tune (d level : Nat) (flag : Bool) : Zlib.Header :=
  let info := choose d 7
  let base := 16*info+8
  let f := 64*(level%4)+32*flag.toNat
  ⟨info,level%4,flag,(31-(256*base+f)%31)%31⟩

theorem valid {d : Nat} (ok : d ≤ 32768) (level : Nat) (flag : Bool) :
    (tune d level flag).Valid ∧ d ≤ (tune d level flag).window := by
  have info := room (show d ≤ size 7 from ok)
  refine ⟨?_,info.2⟩
  simp only [tune,Zlib.Header.Valid,Zlib.Header.cmf,Zlib.Header.flags]
  omega

variable {w level : Nat} {flag : Bool} {ts : List LZ.Token}
    {body xs h g other : Bytes} {z : Zlib.Header}

theorem tuned (form : Spells .complete body ts) (original : Stream .complete w h xs body)
    (same : LZ.Expands (Fused.policy w) g ts xs) :
    let t := tune (LZ.Credit.bill ts).reach level flag
    t.Valid ∧ Stream .complete t.window g xs body ∧
    ∀ z : Zlib.Header, ∀ dict out, Stream .complete z.window dict out body →
      t.info ≤ z.info ∧ t.window ≤ z.window := by
  have lim := (LZ.Credit.possible.mp ⟨_,form.output.mp original⟩).2.2
  have ok := valid (Nat.le_trans lim (Nat.min_le_left ..)) level flag
  refine ⟨ok.1,form.output.mpr (LZ.Credit.renew same _ rfl rfl ?_ rfl),?_⟩
  · exact Nat.le_min.mpr ⟨Nat.le_trans lim (Nat.min_le_left ..),ok.2⟩
  · intro z seed out competing
    have bound := (LZ.Credit.possible.mp ⟨_,form.output.mp competing⟩).2.2
    have less := minimum (i := z.info) (Nat.le_trans bound (Nat.min_le_right ..)) 7
    exact ⟨less,Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.add_le_add_left less 8)⟩

end RCompress.Deflate.Context
