import RCompress.Formats.Container.SparseDirectory

namespace RCompress.Container.Stream.Pressure.Small

def Early (z : LayoutState) := ∃ xs, z.pending = .prior xs

theorem initial (p : Profile) (b : UInt8) : Early (LayoutState.start p b) := by
  rw [LayoutState.start];split <;> exact ⟨[],rfl⟩

theorem rise {z : LayoutState} {a : Located} (p : Profile) (old : Early z)
    (no : a.directory = none) :
    Early (z.step p a) ∧ z.pending.volume ≤ (z.step p a).pending.volume := by
  obtain ⟨rev,seen⟩ := old
  cases z with
  | compact => exact ⟨⟨[],rfl⟩,Nat.le_refl _⟩
  | extended c t q =>
    change q = .prior rev at seen
    subst q
    cases h : a.entry with
    | none =>
      rw [LayoutState.step,Early,LayoutState.pending,LayoutState.pending,Debt.step,h,no]
      exact ⟨⟨rev,rfl⟩,Nat.le_refl _⟩
    | some e =>
      rw [LayoutState.step,Early,LayoutState.pending,LayoutState.pending,Debt.step,h]
      exact ⟨⟨e::rev,rfl⟩,Nat.le_add_left (Debt.bytes rev) e.head.length⟩

theorem separate {α β : Type} {f : α → Option β} {a : α} {xs : List α}
    (none : (a::xs).filterMap f = []) : f a = Option.none ∧ xs.filterMap f = [] := by
  rw [List.filterMap_cons] at none
  cases h : f a <;> rw [h] at none
  · exact ⟨rfl,none⟩
  · contradiction

def final (p : Profile) (z : LayoutState) (cs : List Located) :=
  (cs.foldl (LayoutState.step p) z).pending.volume

theorem saved {cs : List Located} {z : LayoutState} (p : Profile) (start : Early z)
    (empty : cs.filterMap Located.directory = []) : z.pending.volume ≤ final p z cs := by
  induction cs generalizing z with
  | nil => exact Nat.le_refl _
  | cons a cs ih =>
    obtain ⟨no,more⟩ := separate empty
    obtain ⟨ok,increase⟩ := rise p start no
    exact Nat.le_trans increase (ih ok more)

theorem lastBill {cs : List Located} {z : LayoutState} {p : Profile} {m : Nat} {c : Chunk}
    (start : Early z) (empty : cs.filterMap Located.directory = []) (visit : Visit p z cs m c) :
    m ≤ final p z cs := by
  induction visit with
  | first => exact saved p start empty
  | later _ ih =>
    obtain ⟨no,more⟩ := separate empty
    exact ih (rise p start no).1 more

theorem plateau (p : Profile) {cs : List Located} (z : LayoutState)
    (no : cs.filterMap Located.directory = []) (blank : cs.filterMap Located.entry = []) :
    final p z cs = z.pending.volume := by
  induction cs generalizing z with
  | nil => rfl
  | cons a cs ih =>
    obtain ⟨d,ds⟩ := separate no
    obtain ⟨e,es⟩ := separate blank
    change final p (z.step p a) cs = _
    rw [ih _ ds es]
    cases z with
    | compact => rfl
    | extended =>
      rw [LayoutState.step,LayoutState.pending,LayoutState.pending,Debt.step,e,d]

end RCompress.Container.Stream.Pressure.Small

namespace RCompress.Container.Stream.Pressure.Small

variable {p : Profile} {xs : Bytes} {f : Frame} {cap : Nat}

theorem terminal {cs : List Located} (p : Profile) (z : LayoutState)
    (no : cs.filterMap Located.directory = []) (endAt : Ends cs) :
    final p z cs + 2 ≤ bill .stream p z cs := by
  obtain ⟨pre,a,post,rfl,empty,amount,more⟩ := endAt
  induction pre generalizing z with
  | nil =>
    rw [List.nil_append] at no ⊢
    have gap : (a::post).filterMap Located.entry = [] := by
      rw [List.filterMap_cons,empty,more]
    rw [plateau p z no gap,bill]
    exact Nat.le_trans (Nat.add_le_add_left amount _) (Nat.le_max_left ..)
  | cons x xs ih =>
    rw [List.cons_append] at no ⊢
    obtain ⟨_,rest⟩ := separate no
    rw [bill]
    exact Nat.le_trans (ih (z.step p x) rest) (Nat.le_max_right ..)

theorem ordinary {a : Located} {cs : List Located} (p : Profile) (z : LayoutState)
    (mem : a ∈ cs) : extra a.chunk ≤ bill .stream p z cs := by
  induction cs generalizing z with
  | nil => contradiction
  | cons x xs ih =>
    rw [bill]
    rcases List.mem_cons.mp mem with rfl|more
    · exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_max_left ..)
    · exact Nat.le_trans (ih _ more) (Nat.le_max_right ..)

theorem base (file : Structure p f xs) : 2 ≤ frameBill .stream p f := by
  obtain ⟨a,mem,_,_,_,_,enough⟩ := present file
  exact Nat.le_trans enough (ordinary _ _ mem)

theorem compact (p : Profile) (z : ProfileOrder.Code false) (cs : List Located) :
    final p (.compact z) cs = 0 := by
  induction cs generalizing z with
  | nil => rfl
  | cons x xs ih => exact ih _

theorem high (file : Structure p f xs) (no : f.entries.filterMap Located.directory = [])
    {m : Nat} {c : Chunk} (hit : Visit p (LayoutState.start p f.flags) f.entries m c) :
    m + 2 ≤ frameBill .stream p f := by
  have le := lastBill (initial ..) no hit
  by_cases ext : p.convention.footer f.flags
  · exact Nat.le_trans (Nat.add_le_add_right le _) (terminal p _ no (ended file ext))
  · rw [LayoutState.start,ite_eq_right ext,compact] at le
    have := base file
    omega

end RCompress.Container.Stream.Pressure.Small

namespace RCompress.Container.Stream.Pressure.Small

theorem limit {xs : Bytes} {p : Profile} {f : Frame} {cap : Nat}
    (file : Structure p f xs) (fit : Admitted cap f.chunks) (tiny : cap < 8) :
    frameBill .fixed p f ≤ frameBill .stream p f + (cap-3) := by
  have witnessBound : Bounds 9 cap f.entries := by
    refine ⟨?_,fun _ mem => (Debt.in_frame file.1 fit mem).1⟩
    intro a mem
    obtain ⟨_,_,_,ok,_,_⟩ := file.1.spans mem
    exact ok.1.2
  have low := feasible file fit
  by_cases larger : frameBill .stream p f < frameBill .fixed p f
  · obtain ⟨x,c,h,eq⟩ := witness (p := p) (z := LayoutState.start p f.flags)
      (cs := f.entries) (r := .fixed) (t := .stream) larger (Nat.le_refl _)
    have upper := high file (absent file fit tiny) h
    have size := (h.fits witnessBound).2
    rw [Reader.pay,(Buffered.normal c).1] at eq
    unfold frameBill at *
    omega
  · omega

end RCompress.Container.Stream.Pressure.Small

namespace RCompress.Container.Stream.Pressure.Small
open Wire ByteGrammar Varint.Stream.Terminal

def pad (n : Nat) : Chunk := ⟨expand 9 n,n,.padding n⟩

def short (c : Convention) (n : Nat) : Frame :=
  ⟨c.encode false,[Fill.unit,pad n]⟩

def wire (c : Convention) (n : Nat) : Bytes :=
  Frame.signature ++ c.encode false :: (Fill.head ++
    (expand 9 n ++ List.replicate n 0))

theorem valid (p : Profile) {n : Nat} (hi : n < 2^63) :
    Structure p (short p.convention n) (wire p.convention n) := by
  have h : Chunk.parser.accepts (pad n) (expand 9 n ++ List.replicate n 0) :=
    Chunk.parser_iff.mpr ⟨Fill.legal (by decide) (by decide) hi,_,
      Piece.Word.padding n,List.length_replicate,rfl⟩
  have series : Sequence Chunk.parser [pad n] (expand 9 n ++ List.replicate n 0) := by
    simpa only [List.append_nil] using Sequence.cons h .nil
  refine ⟨⟨(p.convention.inverse false).2,_,Sequence.cons Fill.single series,rfl⟩,?_⟩
  have ev : (short p.convention n).entries.filterMap event = [.part .whole] := by
    rw [Frame.entries,offsets_eq];rfl
  have flags : (short p.convention n).flags = p.convention.encode false := rfl
  rw [Layout,ev,flags,(p.convention.inverse false).1]
  refine ⟨Gaps.normal 1,Closing.compact ?_⟩
  rw [Frame.entries,offsets_eq,short]
  simp only [locate,List.forall_mem_cons]
  exact ⟨trivial,trivial,by simp⟩

theorem admitted (p : Policy) (s : Brotli.Standard) {n cap : Nat}
    (lo : 3 ≤ n) (hi : n < 2^63) (bound : n ≤ cap) {parts : List Bytes}
    (same : parts.flatten = wire p.profile.convention n) :
    ∃ a, Extraction.decode p s 0 cap parts = some (a,0) := by
  obtain ⟨t,run,clean,_⟩ := Gaps.progress p s {} ⟨rfl,rfl,rfl⟩ 5
    (Store.piece []) (.inr (.inl rfl))
  have done : t.Final := by
    refine ⟨by rw [clean.1];trivial,clean.2.1,?_⟩
    unfold Repeats.Consistent
    rw [clean.2.2]
    exact .inl rfl
  refine ⟨_,Extraction.accepted.mpr ⟨short p.profile.convention n,t,
    by rw [same];exact valid _ hi,?_,?_,done,rfl⟩⟩
  · simp only [Admitted,short,List.forall_mem_cons]
    exact ⟨Nat.le_trans lo bound,bound,by simp⟩
  · rw [Frame.entries,offsets_eq]
    exact .cons run (.cons .pad .nil)

theorem prices (p : Profile) {n : Nat} (lo : 3 ≤ n) :
    frameBill .stream p (short p.convention n) = 2 ∧
    frameBill .fixed p (short p.convention n) = n-1 ∧
    frameBill .pocket p (short p.convention n) = n-1+9 := by
  have eq (r : Reader) :
      frameBill r p (short p.convention n) = max (r.pay Fill.unit) (r.pay (pad n)) := by
    rw [frameBill,Frame.entries,offsets_eq,short,LayoutState.start]
    simp only [(p.convention.inverse false).1,Bool.false_eq_true,↓reduceIte,locate,bill,LayoutState.step,
      LayoutState.pending,show (Debt.prior []).volume = 0 by rfl,Nat.zero_add,Nat.max_zero]
  rw [eq,eq,eq]
  have a : Reader.stream.pay Fill.unit = 2 := rfl
  have b : Reader.fixed.pay Fill.unit = 2 := rfl
  have c : Reader.pocket.pay Fill.unit = 3 := rfl
  rw [a,b,c,show Reader.stream.pay (pad n) = 0 from rfl]
  simp only [Reader.pay,Buffered.delta,pad,Buffered.header,extent,Bool.false_eq_true,↓reduceIte,
    ite_eq_right (by omega : ¬ n = 0)]
  omega

end RCompress.Container.Stream.Pressure.Small
