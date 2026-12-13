import RCompress.Cost.ScanCharge

namespace RCompress.Brotli.Micro.Split
open Wire

variable {k w q j : Nat} {a : AtCode k} {t : Trial} {out : LZ.Buffer}
  {current : Option (Client k)}

def priced (w q : Nat) (out : LZ.Buffer) : Route k → Bill
  | .active c =>
    match Capped.collect q c out with
    | some x => bill w x.current
    | none => {}
  | _ => {}

theorem grantedActive (room : 24 ≤ w) (c : Cursor k) (out : LZ.Buffer) (q : Nat) :
    Covers w 0 (priced w q out (.active c)) (respond w q out (.active c)) := by
  rw [priced,respond,complete]
  cases Capped.collect q c out with
  | none => exact ⟨0,trivial,Nat.zero_le _⟩
  | some state => exact allocated room state.current state.output

def Bill.prepend (old : Nat) (b : Bill) := {b with calls := b.calls+old}

theorem Covers.pay {b : Bill} {client : Option (Client k)} {charge : Nat}
    (base : Covers w 0 b client) (ok : charge ≤ j) :
    Covers w j (Bill.prepend charge b) client := by
  obtain ⟨i,live,h⟩ := base
  exact ⟨i,live,by simp only [Bill.prepend];omega⟩

theorem resumeBill (room : 24 ≤ w) (ok : Chargeable w j t) (a : AtCode k) (q : Nat)
    (out : LZ.Buffer) :
    Covers w j (Bill.prepend (calls t) (priced w q out (route a t)))
      (respond w q out (route a t)) := by
  obtain ⟨used,miss,ended,active⟩ := ok
  rw [route];split
  next => exact ⟨0,trivial,by simp only [Bill.prepend,calls,priced,respond,fee];omega⟩
  next cats c r hit =>
    apply (grantedActive room _ out q).pay
    rw [calls,ended _ _ hit,Nat.add_zero];exact used
  next p bs hit =>
    exact ⟨_,active p bs hit,by simp only [Bill.prepend,calls,priced,respond,fee];omega⟩

def invoice (w q : Nat) (current : Option (Client k)) (xs : Bytes) : Bill :=
  match current with
  | none => {}
  | some state =>
    match state.mode with
    | .plain cursor => priced w q state.out (.active (beginPacket cursor xs))
    | .staged delay =>
      let t := Script.scan w delay.program (delay.bits++unpack xs) {}
      Bill.prepend (calls t) (priced w q state.out (route delay.start t))

theorem covered (room : 24 ≤ w) (ok : Reserve w j current) (q : Nat) (xs : Bytes) :
    Covers w j (invoice w q current xs) (receive w q current xs) := by
  cases current with
  | none => exact ⟨0,trivial,Nat.zero_le _⟩
  | some client =>
    obtain ⟨out,m⟩ := client
    cases m with
    | plain c =>
      have base := grantedActive room (beginPacket c xs) out q
      exact base.pay (Nat.zero_le j)
    | staged d => exact resumeBill room (chargeable ok _) d.start q out

def sum (w q : Nat) (current : Option (Client k)) : List Bytes → Bill
  | [] => {}
  | x::xs =>
    let here := invoice w q current x
    let next := receive w q current x
    let tail := sum w q next xs
    ⟨here.calls+tail.calls,here.allowance+fee next+tail.allowance⟩

theorem coveredAll (room : 24 ≤ w) (ok : Reserve w j current) (q : Nat) (parts : List Bytes) :
    let b := sum w q current parts
    b.calls ≤ j+b.allowance := by
  induction parts generalizing current j with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨r,ready,bound⟩ := covered room ok q x
    have cost := ih ready
    dsimp only [sum] at *
    omega

theorem callsBound (room : 24 ≤ w) (ctx : ContextTables) (src : Sources)
    (ext : Bool) (k q : Nat) (parts : List Bytes) :
    let b := sum w q (some ⟨#[],initial ctx src ext k⟩) parts
    b.calls ≤ b.allowance := by
  simpa only [Nat.zero_add] using coveredAll (current := some ⟨#[],initial ctx src ext k⟩)
    (j := 0) room trivial q parts

end RCompress.Brotli.Micro.Split
