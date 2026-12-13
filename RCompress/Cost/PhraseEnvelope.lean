import RCompress.Cost.PacketCharge

namespace RCompress.Brotli.Encode
open Wire Write.Train

variable {p : Distances} {r t : Recent} {qs : List Packet} {ps : List Phrase}
  {prior xs : Bytes} {lim : LZ.Limits} {mode : Config} {x : Plan}

theorem accounting (p : Distances) (qs : List Packet) :
    (qs.map (charge p)).sum =
      8*(litEvents qs).length + 10*(cmdEvents qs).length + 10*(distEvents qs).length + suffix p qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.map_cons,List.sum_cons,ih,charge,litEvents,List.flatMap_cons,
      List.length_append,Write.symbols,List.length_map,cmdEvents,List.length_cons,distEvents,
      List.filterMap_cons,suffix]
    cases q.distance <;> simp <;> omega

theorem body_bound (regular : p.large = false) (path : Meaning lim prior ps xs)
    (sched : Schedule p r ps qs t) : (qs.map (charge p)).sum ≤ 22*xs.length + 34 := by
  induction path generalizing r qs t with
  | nil => cases sched;exact Nat.zero_le _
  | literals =>
    cases sched with
    | cons spell rest =>
      cases rest
      rw [List.map_singleton,List.sum_singleton]
      exact packet_bound regular spell
  | copy range len _ _ ih =>
    cases sched with
    | cons spell later =>
      have := ih later
      have head := packet_bound regular spell
      simp only [residue,Phrase.size] at head
      rw [List.map_cons,List.sum_cons,List.length_append,List.length_append];omega

theorem train_bound (method : Method) (sched : Schedule mode.params r ps qs t)
    (priced : train method mode qs = some x) :
    x.total + suffix mode.params qs ≤ 6034+(qs.map (charge mode.params)).sum := by
  obtain ⟨_,l,c,d⟩ := sched.events
  obtain ⟨lit,hl,next⟩ := Option.bind_eq_some_iff.mp priced
  obtain ⟨cmd,hc,more⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨dist,hd,done⟩ := Option.bind_eq_some_iff.mp more
  cases done
  have first := quote_bound method (d := 8) (n := 256) (by decide) (by decide) (by decide) ⟨by decide,l⟩ hl
  have second := quote_bound method (d := 10) (n := 704) (by decide) (by decide) (by decide) ⟨by decide,c⟩ hc
  obtain ⟨lo,hi⟩ := extent mode
  have third := quote_bound method (d := 10) (n := mode.params.alphabet) (events := distEvents qs)
    (by decide) (by decide) (by omega) ⟨by omega,fun _ h => (d _ h).1⟩ hd
  rw [accounting,Plan.total];dsimp only;omega

theorem header_bound (w : Nat) :
    (normal w).wire.length ≤ 7 := by
  simp only [normal,Window.wire,Bool.false_eq_true,↓reduceIte]
  by_cases a : w = 16 <;> by_cases b : w = 17 <;> by_cases c : w < 16 <;>
    simp [a,b,c]

theorem envelope (method : Method) (w : Nat)
    (path : Meaning lim prior ps xs) (sched : Schedule mode.params r ps qs t)
    (priced : train method mode qs = some x) :
    sizeBits w mode xs.length x qs ≤ 6116+22*xs.length := by
  have head := header_bound w
  have cap : Uniform.extra xs.length ≤ 2 := by unfold Uniform.extra;split <;> first | decide | split <;> decide
  have marker : (Uniform.finalHeader xs.length).length ≤ 28 := by
    simp [Uniform.finalHeader];omega
  have := train_bound method sched priced
  have := body_bound rfl path sched
  rw [sizeBits]
  omega

end RCompress.Brotli.Encode
