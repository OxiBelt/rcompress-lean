import RCompress.Formats.Container.OrderGaps

namespace RCompress.Container.Placement.Trade
open Builder

def latest (es : List Entry) := (es.map Entry.ptr).max?

def room (p : Option Nat) (x : Nat) := p.all (fun a => a+x < 2^63)

def Covered (t : Template) := t.moves → t.repeated ∈ t.later.map Entry.ptr

theorem covers (s : Split) : Covered s.template := by
  simp only [Covered,Split.template,Bool.and_eq_true]
  rintro ⟨left,right⟩
  have l := Option.isNone_iff_eq_none.mp left
  obtain ⟨b,r⟩ := Option.isSome_iff_exists.mp right
  rw [l,r]
  change b ∈ (s.right.filterMap Located.entry).map Entry.ptr
  obtain ⟨pre,a,tail,eq,h,_⟩ := List.findSome?_eq_some_iff.mp r
  have mem : a ∈ s.right := by rw [eq];simp
  obtain ⟨e,entry,ptr⟩ : ∃ e, a.entry = some e ∧ e.ptr = b := by
    unfold Located.echo at h
    unfold Located.entry
    cases t : a.chunk.value <;> rw [t] at h
    case content g raw payload =>
      obtain ⟨k,c⟩ := g
      cases k <;> cases h
      exact ⟨_,rfl,rfl⟩
    all_goals contradiction
  exact List.mem_map.mpr ⟨e,List.mem_filterMap.mpr ⟨a,mem,entry⟩,ptr⟩

theorem room_iff (es : List Entry) (x : Nat) :
    room (latest es) x ↔ ∀ a ∈ es.map Entry.ptr, a+x < 2^63 := by
  rw [room,latest,Option.all_eq_true]
  constructor
  · intro ok a mem
    cases h : (es.map Entry.ptr).max? with
    | none =>
      have eq := List.max?_eq_none_iff.mp h
      rw [eq] at mem;contradiction
    | some top =>
      have := of_decide_eq_true (ok top h)
      have := (List.max?_eq_some_iff.mp h).2 _ mem
      omega
  · intro ok a h;exact decide_eq_true (ok a (List.max?_mem h))

end RCompress.Container.Placement.Trade

namespace RCompress.Container.Placement.Trade
open SelfSize

variable {t : Template} {x : Nat}

theorem can_shift (ok : (shifted t 0).Valid) (seen : Covered t) :
    (shifted t x).Valid ↔ room (latest t.later) x := by
  rw [room_iff]
  have rep := ok.1
  have initial : shifted t 0 = ⟨t.repeated,t.before++t.later⟩ := by
    rw [shifted,show relocate 0 = id by funext a;cases a;rfl]
    simp
  rw [initial] at rep ok
  change t.repeated < 2^63 at rep
  obtain ⟨preserved,following⟩ := List.forall_mem_append.mp ok.2
  constructor
  · intro legal a h
    obtain ⟨e,mem,rfl⟩ := List.mem_map.mp h
    exact address t x legal e mem
  · intro le
    constructor
    · change (if t.moves then t.repeated+x else t.repeated) < 2^63
      split
      next yes => exact le _ (seen yes)
      next => exact rep
    · intro e h
      rcases List.mem_append.mp h with first|later
      · exact preserved e first
      obtain ⟨z,mem,rfl⟩ := List.mem_map.mp later
      exact ⟨le _ (List.mem_map_of_mem mem), (following _ mem).2⟩

theorem bounded (n : Nat) :
    Activation.frame n ≤ 2^63+8 ↔ n < 2^63 := by
  rw [Activation.frame]
  constructor
  · intro fit
    by_cases small : width n ≤ 9
    · exact (Wire.Varint.size_iff.mp small).2
    · omega
  · intro legal
    have := (show width n ≤ 9 from (Wire.Varint.accepts_put legal).2)
    omega

def limits (high : Option Nat) (x : Nat) :=
  room high x && x ≤ 2^63+8

theorem check (ok : (shifted t 0).Valid) (seen : Covered t) :
    Placement.valid (shifted t (solve t)) ↔ limits (latest t.later) (solve t) := by
  rw [valid_iff,Chunk.Writable,body_length,limits,Bool.and_eq_true,decide_eq_true_eq]
  change (shifted t _).Valid ∧ _ ↔ _
  rw [← can_shift ok seen]
  apply and_congr_right
  intro shiftedOk
  rw [← bounded]
  have eq := exact_span (t := t) shiftedOk
  rw [target,span_eq] at eq
  rw [show Activation.frame (payload (shifted t (solve t))) = solve t from eq]

end RCompress.Container.Placement.Trade

namespace RCompress.Container.Placement.Trade
open Builder

def passes (s : Split) (x : Nat) :=
  Placement.valid (dir (s.front++s.back)) && limits (latest s.template.later) x

theorem admissible (s : Split) :
    s.pick.isSome ↔ passes s (solve s.template) := by
  rw [passes,Bool.and_eq_true,Option.isSome_iff_exists]
  constructor
  · rintro ⟨d,hit⟩
    have base := Batch.safe_base s hit
    refine ⟨base,?_⟩
    rw [← Batch.constant_dir] at base
    rw [Split.pick,Streams.choices s.ordered] at hit
    obtain ⟨ok,rfl⟩ := chosen.mp hit
    exact (check (valid_iff.mp base).1 (covers s)).mp (valid_iff.mpr ok)
  · rintro ⟨base,ok⟩
    rw [← Batch.constant_dir] at base
    rw [Split.pick,Streams.choices s.ordered]
    exact ⟨_,chosen.mpr ⟨valid_iff.mp ((check (valid_iff.mp base).1 (covers s)).mpr ok),rfl⟩⟩

theorem emit_ok (p : Profile) (s : Split) :
    (s.emit p).isSome ↔ s.allowed ∧ passes s (solve s.template) := by
  by_cases h : s.allowed <;> simp [Split.emit,h,admissible]

end RCompress.Container.Placement.Trade
