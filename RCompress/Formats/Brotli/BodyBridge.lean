import RCompress.Formats.Brotli.AddressBody
import RCompress.Formats.Brotli.InstructionTransfer

namespace RCompress.Brotli.Bridge
open Wire Resize

def reframe (e : Environment) (w : Nat) (b : Bool) : Environment :=
  {e with window := w, large := b}

variable {p : Transfer} {e : Environment} {s : Categories} {h out : History} {w k : Nat}
  {bs : Bits} {ss : List Site} {op : Instruction} {b : Bool}

/-- The large flag affects decoding the numeric reference, not
    executing the resolved reference at a fixed window. -/
theorem flag_iff : Applies (reframe e w b) h op out ↔ Applies (resize e w) h op out := by
  rw [Applies,Applies]
  split
  · rfl
  · constructor <;> intro ok <;> cases ok with
    | localCopy le sem len eq => exact .localCopy le sem len eq
    | shared a c d sem len eq => exact .shared a c d sem len eq
    | transformed a c d selected word => exact .transformed a c d selected word

theorem trace_move (ok : p.Sound)
    (tr : Traced e (p.coder e.large) s h k out bs ss)
    (stable : Stable e.sources.lz.size e.window w ss) (b : Bool) :
    Traced (reframe e w b) (p.coder b) s h k out bs ss := by
  induction tr with
  | endBlock yes => exact .endBlock yes
  | @command s h k op a next finalState bits tail pos cmd valid sem room _ ih =>
    rw [Stable,List.forall_mem_append] at stable
    have eq := characterize.mp stable.1
    rw [account] at eq
    have same : plan e (p.coder e.large) s h k =
        plan (reframe e w b) (p.coder b) s h k :=
      Transfer.instruction_eq ok e.large b _ _ _ _ _ _
    rw [same] at cmd
    exact .command pos cmd valid (flag_iff.mpr ((applies eq).mpr sem)) room (ih stable.2)

theorem add_sites {c : Coding} (run : Body e c s h k out bs) :
    ∃ ss, Traced e c s h k out bs ss := by
  induction run with
  | endBlock yes => exact ⟨_,.endBlock yes⟩
  | command pos cmd valid sem room _ ih =>
    obtain ⟨_,later⟩ := ih
    exact ⟨_,.command pos cmd valid sem room later⟩

def Readable (p : Transfer) (b : Bool) :=
  (scan b).accepts p (p.wire b)

theorem read_both (yes : Readable p b) (a : Bool) : Readable p a := by
  have reverse := (properties (Grammar.run_append _ yes [])).2.2.2 []
  rw [List.append_nil] at reverse
  rcases (show a = b ∨ a = !b by cases a <;> cases b <;> simp) with rfl|rfl
  · exact yes
  · exact accept_of_run reverse

theorem checked (yes : Readable p b) :
    p.Sound ∧ (coding b).accepts (p.state b) (p.wire b) ∧ FitsOrdinary (p.coder b) := by
  have run := Grammar.run_append _ yes []
  rw [List.append_nil] at run
  obtain ⟨got,fits⟩ := (Bridge.exact (out := p.state b)).mp ⟨_,run,rfl⟩
  exact ⟨(properties run).1,accept_of_run got,fits⟩

theorem ordinary_fit {s : Categories} {c : Coding} (yes : (coding false).accepts (s,c) bs) :
    FitsOrdinary c := by
  obtain ⟨_,_,_,_,books,_,state⟩ := (factor_iff false).mp (Grammar.run_append _ yes [])
  cases state
  simpa only [FitsOrdinary,Control.build,List.toList_toArray,Layout.params,Layout.count]
    using Narrow.bounded_list books

theorem load_control {s : Categories} {c : Coding}
    (yes : (coding b).accepts (s,c) bs) (fits : FitsOrdinary c) :
    ∃ p, Readable p b ∧ bs = p.wire b ∧ (s,c) = p.state b := by
  obtain ⟨p,got,state⟩ := (Bridge.exact (out := (s,c))).mpr ⟨Grammar.run_append _ yes [],fits⟩
  have eq := (properties got).2.2.1
  rw [List.append_nil,List.append_nil] at eq
  rw [List.append_nil,eq] at got
  exact ⟨p,accept_of_run got,eq,state⟩

end RCompress.Brotli.Bridge
