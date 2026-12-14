import RCompress.Experiments.PriceWitness

namespace RCompress.Brotli.Bridge.Spectrum
open Wire PhaseMap Resize Uniform

variable {n : Nat}

theorem directTrace (e : Environment) (h : History)
    (pos : 0 < n) (legal : (fillCommand n).Valid) :
    Traced e (books false 0 (fillCommand n) 0) {} h n (h.put (List.replicate n 0))
      (tailOf (fillCommand n)) [] := by
  let q := fillCommand n
  let op : Instruction := ⟨List.replicate n 0,none,{}⟩
  let next := h.put op.literals
  have len : next.bytes.size = h.bytes.size+n := by simp [next,History.put,op]
  have planOk : (plan e (books false 0 q 0) {} h n).accepts op (tailOf q) := by
    apply accept_of_run
    have read := command_read false 0 0 legal []
    rw [List.append_nil] at read
    obtain ⟨x,y,got⟩ := literal_read false 0 q 0 e.context (h.prior 1) (h.prior 2) [] n []
    change (command (books false 0 q 0) {}).run (tailOf q) = some ((q,{}),[]) at read
    simp only [plan,instruction,Grammar.run_bind,read,Option.bind_some,show q.insert = n by rfl,
      gt_iff_lt,Nat.lt_irrefl,↓reduceIte,got,Grammar.run_pure]
    rfl
  have done : Traced e (books false 0 q 0) op.categories next
      (n-(next.bytes.size-h.bytes.size)) next [] [] := by
    rw [len,Nat.add_sub_cancel_left,Nat.sub_self]
    exact .endBlock rfl
  have step := Traced.command pos planOk (show True from trivial) rfl (Nat.le_of_eq len) done
  rw [List.append_nil] at step
  exact step

def insertBits (last : Bool) (n : Nat) :=
  (Shared.Split.headerBits last n).length+49+(tailOf (fillCommand n)).length

theorem coded (last : Bool) (pos : 0 < n) (hi : n ≤ 16777216) :
    ∃ row, Piece last row ∧ row.effect false = .linear (insertBits last n) := by
  have legal : (fillCommand n).Valid := ⟨by simp [fillCommand];omega,by simp [fillCommand],
    by simp [fillCommand],by simp [fillCommand]⟩
  have pre := triple_read false 0 legal (by decide : 0 < distanceSize false)
  obtain ⟨p,ok,wire,eq⟩ := load_control pre (ordinary_fit pre)
  have state : p.base.categories = {} := (congrArg Prod.fst eq).symm
  have coder : p.coder false = books false 0 (fillCommand n) 0 := (congrArg Prod.snd eq).symm
  let row : Row := ⟨Shared.Split.headerBits last n,.coded p (tailOf (fillCommand n))⟩
  refine ⟨row,?_,?_⟩
  · intro e h
    let src := reframe e e.window false
    have tr : Traced src (p.coder src.large) p.base.categories h n (h.put (List.replicate n 0))
        (tailOf (fillCommand n)) [] := by
      rw [show src.large = false by rfl,state,coder]
      exact directTrace src h pos legal
    have stable : Stable src.sources.lz.size src.window e.window [] := by simp [Stable]
    have moved := trace_move (checked ok).1 tr stable e.large
    exact ⟨_,.part (Shared.Split.coded_header pos hi last) (.coded (read_both ok _) moved)⟩
  · have len : (p.wire false).length = 49 := by rw [← wire,triple_length];rfl
    simp only [row,Row.effect,Transfer.size_eq,len,insertBits]

theorem leading_coded (k : Nat) : Real (72+8*k) := by
  cases k with
  | zero =>
    obtain ⟨r,step,price⟩ := coded true (by decide : 0 < 18) (by decide)
    refine ⟨_,endRow step,?_⟩
    rw [suffixPrice,suffixPrice,price,before_linear]
    decide +kernel
  | succ k =>
    cases k with
    | zero =>
      obtain ⟨r,step,price⟩ := coded false (by decide : 0 < 34) (by decide)
      obtain ⟨rs,tail,length⟩ := last_skip
      refine ⟨_,prepend step tail,?_⟩
      rw [suffixPrice,price,before_linear,length]
      decide +kernel
    | succ k =>
      obtain ⟨r,step,price⟩ := coded false (by decide : 0 < 66) (by decide)
      obtain ⟨rs,tail,length⟩ := many_skips k
      refine ⟨_,prepend step tail,?_⟩
      rw [suffixPrice,price,before_linear,length,show insertBits false 66 = 74 by decide +kernel]
      omega

end RCompress.Brotli.Bridge.Spectrum
