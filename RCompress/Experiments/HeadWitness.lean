import RCompress.Experiments.HeadStart

namespace RCompress.Brotli.Limit.Peak.Offset
open Wire Uniform

def inserted (large : Bool) : Bytes := List.replicate (count large) 0
def history (large : Bool) := ({} : History).put (inserted large)
def expected (large : Bool) := inserted large ++ source
def framed (large : Bool) :=
  pack ((startWindow large).wire ++ (first large ++ payload (widest large)))

theorem stores (large : Bool) (e : Environment) :
    Body e (threeBooks large) {} {} (count large) (history large) (tailOf (op large)) := by
  let cmd : Instruction := ⟨inserted large,none,{}⟩
  have read : (command (threeBooks large) {}).run (tailOf (op large)) =
      some ((op large,{}),[]) := by cases large <;> rfl
  have parsed : (plan e (threeBooks large) {} {} (count large)).accepts cmd (tailOf (op large)) := by
    apply accept_of_run
    obtain ⟨a,z,lit⟩ := zeros large e.context (History.prior {} 1) (History.prior {} 2) [] (count large)
    simp only [plan,instruction,Grammar.run_bind,read,Option.bind_some,
      show (op large).insert = count large from rfl,gt_iff_lt,Nat.lt_irrefl,
      ↓reduceIte,lit,Grammar.run_pure]
    rfl
  have len : (history large).bytes.size = ({} : History).bytes.size+count large := by
    simp [history,History.put,inserted]
  have done : Body e (threeBooks large) cmd.categories (history large)
      (count large-((history large).bytes.size-({} : History).bytes.size)) (history large) [] := by
    rw [len,Nat.add_sub_cancel_left,Nat.sub_self]
    exact .endBlock rfl
  have lo : 0 < count large := by cases large <;> decide
  exact List.append_nil (tailOf (op large)) ▸ Body.command lo parsed (show True from trivial) rfl (Nat.le_of_eq len) done

theorem initial (large : Bool) (e : Environment) (flag : e.large = large) (pos : Nat) :
    MetaBlock e pos {} false (history large) (first large) := by
  subst large
  have codes := ready e.large
  exact .block (start _) (.commands ⟨_,_,_,_,codes,stores _ e,rfl⟩)

theorem last (large : Bool) (e : Environment) (flag : e.large = large) (room : 0 < e.window)
    (pos : Nat) :
    ∃ h, MetaBlock e pos (history large) true h (payload (widest large)) ∧
      h.bytes.toList = expected large := by
  obtain ⟨h,done,out⟩ := body_ok reaches covered (widest large) e room (history large)
  have len : 3*schedule.length = 50640 := by
    simp only [schedule,List.length_append,List.length_replicate]
  rw [len,body_eq] at done
  rw [len] at out
  have ok := describesHeader (widest large)
  subst large
  refine ⟨h,.block (final_ok (n := 50640) (by decide) (by decide))
    (.commands ⟨_,_,_,_,ok,done,rfl⟩),?_⟩
  rw [out,history,History.put_list]
  rfl

theorem valid (ctx : ContextTables) (src : Sources) (flag : Bool) :
    Stream ctx src flag (framed flag) (expected flag) := by
  let w := startWindow flag
  let e := environment ctx src w
  have ok : w.Valid flag := by unfold w startWindow;cases flag <;> simp [Window.Valid]
  have room : 0 < w.size := by unfold w startWindow;cases flag <;> decide
  have wRead := window_read ok []
  rw [List.append_nil] at wRead
  obtain ⟨_,final,eq⟩ := last flag e rfl room (w.wire.length+(first flag).length)
  exact ⟨_,_,_,_,accept_of_run wRead,.more (initial flag e rfl _) (.last final),eq.symm,unpack_pack _⟩

end RCompress.Brotli.Limit.Peak.Offset
