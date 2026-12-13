import RCompress.Formats.Brotli.WireDistance

namespace RCompress.Brotli.Encode
open Wire

variable {bs : Books} {ts : Trees} {xs : Bytes} {p : Distances} {q : Packet} {i : Index}
  {hide : Bool} {n k d : Nat} {h : History} {e : Environment}

theorem ending (good : Command.Valid ⟨xs.length,n,hide⟩)
    (send : Compatible bs ts ⟨xs,n,hide,none⟩) (e : Environment) (h : History) (p : Distances) :
    (plan e (ts.coding p) {} h xs.length).accepts ⟨xs,none,{}⟩
      (wire p bs ⟨xs,n,hide,none⟩) := by
  let packet := Packet.mk xs n hide none
  have omitted : distBits p bs packet = [] := by cases hide <;> rfl
  have first := read_command (q := ⟨xs,n,hide,none⟩) good send p (Write.emit bs.literals xs)
  obtain ⟨x,y,raw⟩ := read_bytes (xs := xs) send.literals p e.context (h.prior 1) (h.prior 2) [] []
  rw [List.append_nil] at raw
  apply accept_of_run
  rw [wire,omitted,List.append_nil]
  rw [plan,instruction,Grammar.run_bind,first]
  simp only [Grammar.run_bind,Option.bind_some,Packet.command,gt_iff_lt,
    Nat.lt_irrefl,↓reduceIte,raw,Grammar.run_pure]
  rfl

theorem linked (room : xs.length < k) (good : Command.Valid ⟨xs.length,n,hide⟩)
    (send : Compatible bs ts ⟨xs,n,hide,some i⟩) (valid : i.Valid p h.recent d)
    (reuse : hide = true → i.code = 0) (e : Environment) :
    ∃ context, (plan e (ts.coding p) {} h k).accepts
      ⟨xs,some ⟨i.code,d,n,context⟩,{}⟩ (wire p bs ⟨xs,n,hide,some i⟩) := by
  let suffix := distBits p bs ⟨xs,n,hide,some i⟩
  have first := read_command (q := ⟨xs,n,hide,some i⟩) good send p (Write.emit bs.literals xs ++ suffix)
  obtain ⟨x,y,raw⟩ := read_bytes (xs := xs) send.literals p e.context (h.prior 1) (h.prior 2) [] suffix
  have ref := read_distance valid reuse send e.context x y []
  rw [List.append_nil] at ref
  refine ⟨contextID e.context 0 x y,accept_of_run ?_⟩
  rw [wire,plan,instruction,Grammar.run_bind,first,Option.bind_some]
  have high := Nat.not_lt_of_ge (Nat.le_of_lt room)
  have diff := Nat.ne_of_lt room
  simp only [Packet.command,gt_iff_lt,high,diff,↓reduceIte,Grammar.run_bind,raw,
    Option.bind_some,List.reverse_nil,List.nil_append,Grammar.run_pure]
  rw [ref];rfl

end RCompress.Brotli.Encode
