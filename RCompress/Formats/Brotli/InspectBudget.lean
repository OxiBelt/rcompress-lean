import RCompress.Formats.Brotli.ObserveFold
import RCompress.Formats.Brotli.SuffixCertificate

namespace RCompress.Brotli.Retention
open Wire Resize

def extraction (d : Sources) (w : Window) := update w.size d.lz.size

def result (m : Observe.Measurement Budget) : Report × Bytes :=
  (⟨m.source,m.state,m.leading⟩,m.decoded)

def inspect (t : ContextTables) (d : Sources) (shared : Bool) (k : Nat) (xs : Bytes) :=
  (Observe.gather (extraction d) {} t d shared k xs).map result

variable {t : ContextTables} {d : Sources} {shared : Bool} {k : Nat}
  {xs out : Bytes} {p : Report}

theorem equivalent (t : ContextTables) (d : Sources) (shared : Bool) (k : Nat) (xs : Bytes) :
    (inspect t d shared k xs).map Prod.snd = decode t d shared k xs := by
  rw [inspect,Option.map_map]
  exact Observe.output (extraction d) {} t d shared k xs

theorem inspect_iff :
    inspect t d shared k xs = some (p,out) ↔
      out.length ≤ k ∧ Certificate t d shared xs out p := by
  rw [inspect,Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨w,budget,leading,bytes⟩,got,eq⟩
    cases eq
    obtain ⟨win,lim,h,bs,ss,mark,run,wire,data,fold,start⟩ :=
      Observe.recover (extraction d) {} got
    exact ⟨lim,win,h,bs,ss,mark,run,data,wire,fold.trans (accumulate_eq ..),start⟩
  · rintro ⟨credit,win,h,bs,ss,mark,run,rfl,rfl,budget,start⟩
    rw [Array.length_toList] at credit
    refine ⟨_,Observe.compute (extraction d) {} win run credit,?_⟩
    rw [result]
    have eq : ss.foldl (extraction d p.source) {} = p.budget :=
      (accumulate_eq ..).trans budget.symm
    simp only [eq,← start]

theorem inspect_oracle (t : ContextTables) (d : Sources) (shared : Bool) (k : Nat)
    (xs : Bytes) :
    inspect t d shared k xs = (Observe.log t d shared k xs).map fun m =>
      (Report.mk m.source (summary m.source.size d.lz.size m.state.reverse) m.leading,m.decoded) := by
  rw [inspect,Observe.fused,Option.map_map]
  apply congrArg (fun f => Option.map f _)
  funext m
  exact congrArg (fun z => (Report.mk m.source z m.leading,m.decoded)) (accumulate_eq ..)

end RCompress.Brotli.Retention
