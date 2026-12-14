import RCompress.Formats.Shared.TrimCatalog

namespace RCompress.Shared.Selection
open Wire Brotli Resize Retention

/-- Independent source and optimizer specification. No catalog,
    proposed edit or computed budget appears on this side. -/
def Optimal (s : Standard) (large : Bool) (limit : Nat) (dict xs out : Bytes)
    (j k : Nat) :=
  out.length ≤ limit ∧ ∃ (f : File) (w : Window), ∃ h body ss mark,
    File.WireWord large f dict ∧ w.Valid true ∧
    Tracked (environment s.context (f.compile s) w) w.wire.length {} h body ss mark ∧
    out = h.bytes.toList ∧ xs = pack (w.wire++body) ∧
    Efficient ss w.bits f.lz.length (ceiling w) j k

variable {s : Standard} {large : Bool} {limit j k : Nat} {dict xs out : Bytes} {q : Catalog}

theorem selected (read : plan s large limit dict xs = some q) (mem : (j,k) ∈ q.menu) :
    q.report.Admits (q.dictionary.compile s) true (q.window j) k ∧
      Optimal s large limit dict xs q.decoded j k := by
  obtain ⟨wire,credit,win,h,body,ss,mark,run,bytes,file,budget,_⟩ := plan_iff.mp read
  have equal : q.menu = choices ss q.report.source.bits q.dictionary.lz.length
      (ceiling q.report.source) := by
    simp only [Catalog.menu,choices,accumulate_eq,budget,File.compile,List.size_toArray,Window.size,
      Retention.size]
  rw [equal] at mem
  have yes := (correct win.1).mp mem
  have legal := yes.1
  refine ⟨⟨?_,rfl,?_⟩,credit,_,_,_,_,_,_,wire,win,run,bytes,file,yes⟩
  · obtain ⟨lo,hi,_⟩ := legal
    cases flag : q.report.source.large <;> simp [Window.Valid,Catalog.window,ceiling,flag,lo] at hi ⊢
    all_goals assumption
  · have ok := Retention.exact.mp legal.2.2
    simp only [File.compile,List.size_toArray,budget,summarize]
    exact ok

theorem exact :
    (∃ q, plan s large limit dict xs = some q ∧ out = q.decoded ∧ (j,k) ∈ q.menu) ↔
      Optimal s large limit dict xs out j k := by
  constructor
  · rintro ⟨_,read,rfl,mem⟩
    exact (selected read mem).2
  · rintro ⟨credit,f,w,h,body,ss,mark,wire,win,run,rfl,rfl,best⟩
    let q : Catalog := ⟨f,⟨w,summary w.size (f.compile s).lz.size ss,
      FirstPad.split mark body⟩,h.bytes.toList⟩
    refine ⟨q,plan_iff.mpr ⟨wire,credit,win,_,_,_,_,run,rfl,rfl,rfl,rfl⟩,rfl,?_⟩
    have mem := (correct win.1).mpr best
    simpa only [Catalog.menu,choices,q,accumulate_eq,File.compile,List.size_toArray,
      Window.size,Retention.size] using mem

end RCompress.Shared.Selection
