import RCompress.Experiments.TradeCommand

namespace RCompress.Shared.Sharp
open Wire Brotli Resize Retention Uniform

variable {b : Bool} {d : Nat}

def start (b : Bool) := Window.mk 10 b
def env (s : Standard) (b : Bool) (n : Nat) :=
  environment s.context ((file n).compile s) (start b)

def item (h : History) (e : Environment) (d : Nat) : Instruction :=
  ⟨[],some (Split.link e h d 4),{}⟩

theorem planned (pos : 0 < d) (allow : (params b).allowed (One.tag d)) (e : Environment) (h : History) :
    (Brotli.plan e (coder b d) {} h 4).accepts (item h e d) (body d) := by
  apply accept_of_run
  have read := command_read false 0 (One.tag d)
    (by unfold cmd One.q Command.Valid;decide : cmd.Valid) (One.payload d)
  change (command (coder b d) {}).run (body d) = some ((cmd,{}),_) at read
  have insert :
      (literals e.context (coder b d) {} (h.prior 1) (h.prior 2) [] cmd.insert).run
        (One.payload d) = some (⟨{},h.prior 1,h.prior 2,[]⟩,One.payload d) := rfl
  simp only [Brotli.plan,instruction,Grammar.run_bind,read,Option.bind_some,
    show ¬ cmd.insert > 4 by decide,↓reduceIte,insert,
    show cmd.insert ≠ 4 by decide,reference_bits pos allow,Grammar.run_pure]
  rfl

def commandEnd (b : Bool) (d : Nat) :=
  finalHeader 4 ++ (declaration b d ++ body d)

theorem term {e : Environment} {h : History}
    (sum : h.available e.window+e.sources.lz.size+1 = d)
    (access : ∀ ctx, e.sources.order ctx = some [table])
    (valid : (params e.large).allowed (One.tag d)) (p : Nat) :
    Tracked e p h (h.put text) (commandEnd e.large d) [⟨h.bytes.size,d⟩] none := by
  have unchanged : h.put [] = h := by simp [History.put]
  have action : Applies e h (item h e d) (h.put text) := by
    change CopySpec e (h.put []) (Split.link e h d 4) (h.put text)
    rw [unchanged]
    refine .transformed (ds := [table]) (out := text) ?_ (Nat.le_refl _)
      (by decide : 4 ≤ 31) (access _) ?_
    · change _ < d;omega
    · change Static 4 [table] (d-h.available e.window-e.sources.lz.size-1) text
      rw [show d-h.available e.window-e.sources.lz.size-1 = 0 by omega]
      exact lookup
  let op := item h e d
  have length : (h.put text).bytes.size = h.bytes.size+4 := by simp [History.put,text]
  have done : Traced e (coder e.large d) op.categories (h.put text)
      (4-((h.put text).bytes.size-h.bytes.size)) (h.put text) [] [] := by
    rw [length,Nat.add_sub_cancel_left,Nat.sub_self];exact .endBlock rfl
  have step := Traced.command (by decide : 0 < 4) (planned (by omega : 0 < d) valid e h)
    (show 0 < 4 by decide) action (Nat.le_of_eq length) done
  have ss : sites h (item h e d) = [⟨h.bytes.size,d⟩] := by
    simp [item,sites,site,Split.link,History.put]
  rw [List.append_nil,List.append_nil,ss] at step
  have compressed : CompressedTrace e h 4 (h.put text)
      (declaration e.large d ++ body d) [⟨h.bytes.size,d⟩] :=
    ⟨_,_,_,_,declared valid,step,rfl⟩
  exact .last (.block (final_ok (by decide : 0 < 4) (by decide)) (.commands compressed))

def terminal (b : Bool) (n : Nat) := commandEnd b (distance n)
def point (n : Nat) : Site := ⟨size n,distance n⟩

end RCompress.Shared.Sharp
