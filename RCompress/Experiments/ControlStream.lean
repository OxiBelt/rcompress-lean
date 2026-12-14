import RCompress.Experiments.ControlPeak
import RCompress.Experiments.PeakStream

namespace RCompress.Brotli.Bridge.Extreme
open Wire Limit.Peak

theorem packet_read (b : Bool) :
    (coding b).accepts (sample.state b) (packet b) := by
  apply accept_of_run
  cases b with
  | false => exact (properties sharp.1).2.1
  | true =>
    have reverse := (properties sharp.1).2.2.2 []
    rw [Bool.not_false,sharp.2.2.1,List.append_nil] at reverse
    exact (properties reverse).2.1

def cats (a : Category) : Categories := ⟨{},{},a⟩

theorem tag (r : Bits) :
    (command (sample.coder false) {}).run r = some ((req,{}),r) := by
  change (if 136 < 704 then do
    let q ← commandLengths 136
    return (q,({} : Category))
    else Grammar.reject : Grammar (Command × Category)).run r = _
  simp only [show 136 < 704 by decide,↓reduceIte,Grammar.run_bind,readLengths,Option.bind_some,
    Grammar.run_pure]

theorem zero (t : ContextTables) (x y : UInt8) (r : Bits) :
    (literals t (sample.coder false) {} x y [] 1).run r = some (⟨{},0,x,[0]⟩,r) := by
  have selected : (sample.coder false).literal 0 (contextID t 0 x y) = some (.single 0) := by
    change (do
      let index ← (Array.replicate 64 0)[64*0+contextID t 0 x y]?
      #[Code.single 0][index]?) = _
    simp [context_bound t 0 x y]
  have kind (r : Bits) : ({} : Category).request.run r = some ({},r) := rfl
  have field : (sample.coder false).modes[0]? = some 0 := rfl
  simp only [literals,Grammar.run_bind,kind,Option.bind_some,
    field,Grammar.requireSome,Grammar.run_pure,selected]
  rfl

theorem ref {a b : Category} {u : Bits} (move : Move a b u) (e : Environment) (h : History)
    (r : Bits) :
    (reference e.context (sample.coder false) a h.recent req ⟨{},0,h.prior 1,[0]⟩).run
      (u ++ (false :: false :: r)) = some ((action e (h.prior 1),b),r) := by
  have bound := move.1
  have dist : (sample.coder false).distance b.current 2 = some symbolBook :=
    Limit.Peak.lookup symbolBook (by decide : 256 ≤ 1024) (by omega : 4*b.current+0 < 1024)
  simp only [reference,show req.implicitDistance = false by rfl,Bool.false_eq_true,↓reduceIte,
    Grammar.run_bind,move.2,Option.bind_some,show req.copy = 2 by rfl,dist,Grammar.requireSome,
    Grammar.run_pure,short_read]
  rfl

theorem one {a b : Category} {u : Bits} (move : Move a b u) (e : Environment) (h : History)
    {n : Nat} (lo : 1 < n) :
    (plan e (sample.coder e.large) (cats a) h n).accepts
      ⟨[0],some (action e (h.prior 1)),cats b⟩ (u++[false,false]) := by
  have distance := ref move e h []
  apply accept_of_run
  rw [plan,Transfer.instruction_eq (properties sharp.1).1 e.large false]
  simp only [instruction,cats,Grammar.run_bind,tag,Option.bind_some,show req.insert = 1 by rfl,
    show ¬1 > n by omega,↓reduceIte,zero,Nat.ne_of_lt lo,distance,Grammar.run_pure]

def events (xs : List Bits) := xs.flatMap fun a => a ++ [false,false]

theorem chain {a z : Category} {xs : List Bits} (path : Visits a xs z) (endAll : z.covered)
    (e : Environment) (room : 0 < e.window) (h : History) :
    ∃ out, Body e (sample.coder e.large) (cats a) h (3*xs.length) out (events xs) ∧
      out.bytes.toList = h.bytes.toList ++ List.replicate (3*xs.length) 0 := by
  induction path generalizing h with
  | nil =>
    have eq : ({} : Category).covered = true := rfl
    exact ⟨h,.endBlock (by simp only [cats,Categories.covered,eq,endAll,Bool.and_self]),by simp⟩
  | @cons a b _ u xs first _ ih =>
    obtain ⟨result,body,eq⟩ := ih endAll (advance h)
    have size := advanceCount h
    have step := one first e h (n := 3*(xs.length+1)) (by omega)
    have rest : 3*(xs.length+1) - ((advance h).bytes.size-h.bytes.size) = 3*xs.length := by omega
    refine ⟨result,.command (by simp) step (by change 0 < 2;decide) (copied h e room)
      (by rw [List.length_cons];omega) (by rwa [List.length_cons,rest]),?_⟩
    rw [eq,advance,History.put_list,List.length_cons,show 3*(xs.length+1) = 3+3*xs.length by omega,
      ← List.replicate_append_replicate,List.append_assoc]
    rfl

def data (b : Bool) := Uniform.finalHeader 50640 ++ (packet b ++ events schedule)

def wire (b : Bool) := pack ((startWindow b).wire ++ data b)

theorem body (e : Environment) (room : 0 < e.window) (pos : Nat) :
    ∃ h, MetaBlock e pos {} true h (data e.large) ∧ h.bytes.toList = source := by
  obtain ⟨h,run,out⟩ := chain reaches covered e room {}
  have len : 3*schedule.length = 50640 := by
    simp only [schedule,List.length_append,List.length_replicate]
  rw [len] at run out
  have last := Uniform.final_ok (by decide : 0 < 50640) (by decide)
  exact ⟨h,.block last (.commands ⟨_,_,_,_,packet_read e.large,run,rfl⟩),out⟩

theorem valid (ctx : ContextTables) (src : Sources) (b : Bool) :
    Stream ctx src b (wire b) source := by
  let w := startWindow b
  have ok : w.Valid b := by unfold w startWindow;cases b <;> simp [Window.Valid]
  have room : 0 < w.size := by unfold w startWindow;cases b <;> decide
  have read := window_read ok []
  rw [List.append_nil] at read
  obtain ⟨_,metaBlock,eq⟩ := body (environment ctx src w) room w.wire.length
  exact ⟨_,_,_,_,accept_of_run read,.last metaBlock,eq.symm,unpack_pack _⟩

theorem header_length : (packet false).length = 25884 := by
  have start : preludeBits.length = 18460 := by
    simp only [preludeBits,List.length_append,catSize,List.length_replicate,
      show (putSmallCount 256).length = 11 by decide +kernel,
      costMap (by decide : 256 ≤ 1024),Uniform.leaf_length]
    rfl
  have book : (specimen.emit 64).length = 29 := by decide +kernel
  simp only [packet,List.length_append,start,emitGroup,List.flatMap_def,
    List.map_replicate,List.length_flatten,List.sum_replicate_nat,show staticPart.layout.count false = 64 by rfl,book]

theorem event_length : (events schedule).length = 34780 := by
  have typeLen : (typeCode.word 1).length = 1 := pair_size (by decide : 1+1 < 258)
  have countLen : (countCode.word 0).length = 1 :=
    (word_length completeCounts 0).trans rfl
  simp only [events,schedule,List.flatMap_def,List.map_append,List.map_replicate,List.flatten_append,
    List.length_append,List.length_flatten,List.sum_replicate_nat,switchBits,typeLen,countLen,low_length]
  rfl

theorem price : (wire false).length = 7586 ∧ (wire true).length = 7844 := by
  simp only [wire,pack_length,data,List.length_append,sharp.2.2.2,header_length,event_length,
    show (startWindow false).wire.length = 1 by rfl,
    show (startWindow true).wire.length = 14 by rfl,
    show (Uniform.finalHeader 50640).length = 20 by rfl]
  decide

end RCompress.Brotli.Bridge.Extreme
