import RCompress.Cost.ModeGrowth
import RCompress.Experiments.ControlStream
import RCompress.Formats.Brotli.Metadata
import RCompress.Formats.Shared.Split

namespace RCompress.Brotli.Bridge.Extreme
open Wire PhaseMap Resize Limit.Peak

def full : Row :=
  ⟨Shared.Split.headerBits false 50640,.coded sample (events schedule)⟩

def finish : Row := ⟨Meta.opening true 0,.aligned []⟩

def family (n : Nat) := List.replicate n full ++ [finish]

theorem available (e : Environment) (room : 0 < e.window) (h : History) :
    ∃ mid ss, Block e h false mid full ss ∧
      mid.bytes.toList = h.bytes.toList ++ List.replicate 50640 0 := by
  obtain ⟨mid,run,eq⟩ := chain reaches covered e room h
  have len : 3*schedule.length = 50640 := by
    simp only [schedule,List.length_append,List.length_replicate]
  rw [len] at run eq
  obtain ⟨ss,tr⟩ := add_sites run
  have original : Readable sample false := by
    have source := accept_of_run sharp.1
    simp only [Readable,packet,Transfer.wire,sample] at source ⊢
    exact source
  have step : Block e h false mid full ss :=
    .part (Shared.Split.coded_header (by decide : 0 < 50640) (by decide) false)
      (.coded (read_both original _) tr)
  exact ⟨_,_,step,eq⟩

theorem realizing (n : Nat) (e : Environment) (room : 0 < e.window) (h : History) :
    ∃ out ss, Program e h out (family n) ss ∧
      out.bytes.toList = h.bytes.toList ++ List.replicate (n*50640) 0 := by
  induction n generalizing h with
  | zero =>
    refine ⟨h,_,.last (.part (Meta.header_ok true (by decide : 0 ≤ 16777216)) (.skip rfl)),?_⟩
    simp
  | succ n ih =>
    obtain ⟨mid,_,step,eq⟩ := available e room h
    obtain ⟨out,_,later,bytes⟩ := ih mid
    rw [family,List.replicate_succ,List.cons_append]
    refine ⟨_,_,.more step later,?_⟩
    rw [bytes,eq,List.append_assoc,List.replicate_append_replicate,Nat.succ_mul,
      Nat.add_comm 50640]

theorem repetitions (n : Nat) : count (family n) = n := by
  simp [count,family,Row.coded,full,finish,List.sum_replicate_nat]

theorem shift (b : Bool) :
    full.effect b = .linear (if b then 62732 else 60684) := by
  have first : (sample.wire false).length = 25884 := header_length
  have second := (Bridge.cost (properties sharp.1).1).1
  rw [first,sharp.2.1] at second
  have size : (Shared.Split.headerBits false 50640).length = 20 := rfl
  cases b with
  | false => simp only [full,Row.effect,size,Transfer.size_eq,first,event_length];rfl
  | true => simp only [full,Row.effect,size,Transfer.size_eq,second,event_length];rfl

theorem scale (n : Nat) (b : Bool) :
    suffixPrice b (family n) = n*(if b then 62732 else 60684)+7 := by
  induction n with
  | zero =>
    simp only [family,List.replicate_zero,List.nil_append,suffixPrice,finish,Row.effect,
      before_align,List.length_nil,Nat.zero_mul]
    rfl
  | succ n ih =>
    rw [family,List.replicate_succ,List.cons_append,suffixPrice,shift,← family,ih,before_linear,
      Nat.succ_mul]; omega

def streams (b : Bool) (n : Nat) := serialize ⟨16,b⟩ (family n)

theorem growth (n : Nat) :
    (streams true n).length = (streams false n).length + 2 + 256*n := by
  rw [streams,streams,← exact_quote,← exact_quote,quoteBytes,quoteBytes,scale,scale]
  change octets (14+(n*62732+7)) = octets (1+(n*60684+7)) + 2 + 256*n
  unfold octets
  omega

def empty : List Row := [⟨stop,.empty⟩]

theorem zero_transfer (t : ContextTables) (d : Sources) :
    convert t d false true 0 ⟨10,true⟩ (serialize ⟨10,false⟩ empty) =
      some (serialize ⟨10,true⟩ empty) := by
  exact convert_iff.mpr ⟨⟨⟨10,false⟩,empty,{},0⟩,
    ⟨by simp [Window.Valid],Nat.le_refl _,[],.last (.part stop_ok .empty),rfl,rfl⟩,
      ⟨by simp [Window.Valid],rfl⟩,rfl⟩

theorem unchanged :
    (serialize ⟨10,true⟩ empty).length = (serialize ⟨10,false⟩ empty).length := by
  rw [← exact_quote,← exact_quote]
  decide +kernel

theorem converted (n : Nat) (t : ContextTables) (d : Sources) :
    convert t d false true (n*50640) ⟨16,true⟩ (streams false n) = some (streams true n) := by
  obtain ⟨out,ss,ok,bytes⟩ := realizing n (environment t d ⟨16,false⟩) (by change 0 < 65520;decide) {}
  have len := congrArg List.length bytes
  simp only [Array.length_toList,List.length_append,List.length_replicate] at len
  have credit : out.bytes.size ≤ n*50640 := by change _ = 0+_ at len; omega
  refine convert_iff.mpr ⟨⟨⟨16,false⟩,family n,out,bound ss⟩,
    ⟨?_,credit,ss,ok,rfl,rfl⟩,⟨?_,rfl⟩,rfl⟩ <;> simp [Window.Valid]

end RCompress.Brotli.Bridge.Extreme
