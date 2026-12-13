import RCompress.Spec.SingleShape

namespace RCompress.Brotli.Run.Collapse
open Wire

variable {s : Nat} {ops : List Op} {ws ds : List Nat} {r t : Repetition}

theorem noCost (on : Supported (.single s) ops) (small : s < 16) :
    encode (.single s) ops = [] := by
  induction ops with
  | nil => rfl
  | cons a ops ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp on
    have same : s = a.symbol := head
    have size : extraBits a.symbol = 0 := by rw [← same];unfold extraBits;split <;> first | omega | split <;> omega
    change a.wire (.single s) ++ encode _ ops = _
    rw [ih tail,Op.wire,size];rfl

theorem chainCost (on : Supported (.single 16) ops) :
    encode (.single 16) ops = putFields 2 (ops.map Op.extra) := by
  induction ops with
  | nil => rfl
  | cons a ops ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp on
    have same : 16 = a.symbol := head
    change a.wire (.single 16) ++ encode _ ops = _
    rw [ih tail,Op.wire,← same];rfl

theorem following (run : Expands r ops ws t) (on : Supported (.single 16) ops)
    (p : Digits 4 ds (old r 16)) :
    Digits 4 (ds ++ ops.map Op.extra) (old r 16 + ws.length) := by
  induction run generalizing ds with
  | nil => simpa
  | @cons r t a ops ws valid _ _ ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp on
    have symbol : a.symbol = 16 := Eq.symm head
    have small : a.extra < 4 := by have := valid.2;rw [symbol] at this;exact this
    have update := replaces r 16 a.extra (by decide)
    have result := ih tail (ds := ds++[a.extra]) (by
      rw [Op.effect,symbol]
      exact p.more small)
    rw [List.length_append,List.length_replicate,List.map_cons,← Nat.add_assoc,Op.effect,
      symbol,update.1]
    rw [List.append_assoc,List.singleton_append,Op.effect,symbol] at result
    exact result

theorem initial (run : Expands {} ops ws t) (on : Supported (.single 16) ops)
    (pos : 0 < ws.length) : Digits 4 (ops.map Op.extra) ws.length := by
  cases run with
  | nil => contradiction
  | @cons _ _ a ops ws valid _ tail =>
    obtain ⟨head,rest⟩ := List.forall_mem_cons.mp on
    have symbol : a.symbol = 16 := Eq.symm head
    have small : a.extra < 4 := by have := valid.2;rw [symbol] at this;exact this
    have result := following tail rest (ds := [a.extra]) (by
      rw [Op.effect,symbol];exact .first small)
    rw [List.length_append,List.length_replicate,List.map_cons,Op.effect,symbol]
    rw [Op.effect,symbol] at result
    exact result

def tagBits := putFields 2 (digits 4 256)
def payload (s : Nat) : Bits := if s = 16 then tagBits else []

theorem eight : tagBits.length = 8 := by decide +kernel

theorem exact_payload (run : Expands {} ops (flat (value s)) t)
    (on : Supported (.single s) ops) (limit : s ≤ 16) :
    encode (.single s) ops = payload s := by
  by_cases special : s = 16
  · subst s
    have shape : (flat (value 16)).length = 256 := by rw [flat,List.length_replicate];rfl
    have got := initial run on (by omega)
    rw [chainCost on,payload,ite_eq_left rfl,tagBits,← shape,got.unique (by decide)]
  · rw [payload,ite_eq_right special];exact noCost on (by omega)

end RCompress.Brotli.Run.Collapse
