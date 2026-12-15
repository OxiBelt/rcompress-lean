import RCompress.Algorithms.Waves.RunGeneration
import RCompress.Algorithms.Waves.WavePackets

namespace RCompress.LZ.Wave.Shortcut.Bands

variable {α : Type} (push : α → Op → α)

def repeatOp (s : α) (r : Run) := Input.copies push r.distance s r.count

def issue (cap : Nat) (s : α) : Token → α
  | .lit b => push s (.byte b)
  | .copy d n => generate (repeatOp push) cap d n s

def feed (cap : Nat) (s : α) (ts : List Token) := ts.foldl (issue push cap) s

theorem repeated (rs : List Run) (s : α) :
    rs.foldl (repeatOp push) s = (expand rs).foldl push s := by
  rw [expand,List.foldl_flatMap]
  exact congrArg (fun f => rs.foldl f s)
    (funext fun a => funext fun r => Input.copied push r.distance a r.count)

theorem copy_eq (cap d n : Nat) (s : α) :
    generate (repeatOp push) cap d n s = (copy cap d n).foldl push s := by
  by_cases pos : 0 < d
  · rw [fold _ pos,repeated,exact pos]
  · rw [show d = 0 by omega]
    have eq : copy cap 0 n = List.replicate n (.back 0) := by
      simp only [copy,offset,Nat.mul_zero,List.map_const',List.length_range]
    rw [eq,← Input.copied,generate,loop]
    by_cases empty : n = 0
    · subst n;rfl
    · rw [ite_eq_right empty,ite_eq_right (by omega)]
      rfl

theorem word (cap : Nat) (s : α) (t : Token) :
    issue push cap s t = (Shortcut.spell cap t).foldl push s := by
  cases t with
  | lit => rfl
  | copy => exact copy_eq ..

theorem fused (cap : Nat) (s : α) (ts : List Token) :
    feed push cap s ts = (Shortcut.program cap ts).foldl push s := by
  rw [feed,Shortcut.program,List.foldl_flatMap]
  exact congrArg (fun f => ts.foldl f s) (funext fun a => funext fun t => word push cap a t)

theorem packets (cap : Nat) (s : α) (parts : List (List Token)) :
    parts.foldl (feed push cap) s = feed push cap s parts.flatten := by
  rw [feed,List.foldl_flatten];rfl

end RCompress.LZ.Wave.Shortcut.Bands

namespace RCompress.LZ.Wave.Shortcut.Bands
open Local.Roll

def silent : List Token → Bool
  | [] => true
  | t::ts => (t.size == 0) && silent ts

theorem silent_eq (cap : Nat) (ts : List Token) :
    silent ts = (Shortcut.program cap ts).isEmpty := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [silent,ih,Bool.eq_iff_iff]
    have eq : Shortcut.program cap (t::ts) =
        Shortcut.spell cap t ++ Shortcut.program cap ts := rfl
    rw [eq,Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff,List.isEmpty_iff,
      List.append_eq_nil_iff,← List.length_eq_zero_iff (l := Shortcut.spell cap t),Shortcut.count]

def estimate (cap : Nat) (menu : List Mode) (f : Fee) (ts : List Token) : Option Nat :=
  if silent ts || menu.any (fun m => decide (0 < m.width)) then
    let w := Local.widest menu
    let seed := (Local.start w (Local.depth w) menu,
      Register.begin (Register.bits f menu) w,0)
    let sorted := Local.Skip.sorted f menu
    let update := Local.combine (fun z ages => Register.sumStep f z (Local.Skip.select sorted ages))
    some (feed update cap seed ts).2.2
  else none

theorem estimate_eq (cap : Nat) (menu : List Mode) (f : Fee) (ts : List Token) :
    estimate cap menu f ts = Local.Skip.estimate menu f (Shortcut.program cap ts) := by
  simp only [estimate,silent_eq cap,fused]
  rfl

theorem optimum {p : Limits} {h v : Bytes} {ts : List Token}
    (valid : Expands p h ts v) (cap : Nat) (menu : List Mode) (f : Fee) :
    estimate cap menu f ts = (oracle menu f (Shortcut.program cap ts)).map (bill f) := by
  rw [estimate_eq,Local.Skip.price_eq (Shortcut.accurate cap valid),DP.agrees]

end RCompress.LZ.Wave.Shortcut.Bands
