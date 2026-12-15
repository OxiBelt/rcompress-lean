import RCompress.Formats.Container.RowSeries

namespace RCompress.Wire.Handoff

variable {σ α τ β ι : Type}

def place (init : ι → α → τ) (q : ι) : Gate σ α → Option ((ι × σ) ⊕ τ)
  | .reject => none
  | .need x => some (.inl (q,x))
  | .accept a => some (.inr (init q a))

def reader (p : Scanner σ α) (init : ι → α → τ) (h : Consumer τ β) : Consumer ((ι × σ) ⊕ τ) β where
  step q b := match q with
    | .inl (z,s) => place init z (p.next s b)
    | .inr t => (h.step t b).map Sum.inr
  close q := match q with
    | .inl _ => none
    | .inr t => h.close t

theorem right (p : Scanner σ α) (init : ι → α → τ) (h : Consumer τ β) (s : τ) (xs : Bytes) :
    (reader p init h).finish (.inr s) xs = h.finish s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [Consumer.first,Consumer.first,reader]
    dsimp only
    cases hit : h.step s x with
    | none => rfl
    | some q => exact ih q

theorem change (q : ι) (p : Scanner σ α) (init : ι → α → τ) (h : Consumer τ β) (s : Gate σ α)
    (xs : Bytes) :
    (place init q s).bind (fun z => (reader p init h).finish z xs) =
      (p.fromState s xs).bind (fun (a,tail) => h.finish (init q a) tail) := by
  induction xs generalizing s with
  | nil =>
    cases s with
    | need | reject => rfl
    | accept a => rw [Scanner.accept_eq];rfl
  | cons b xs ih =>
    cases s with
    | need t =>
      rw [place,Option.bind_some,Consumer.first,Scanner.need_eq]
      exact ih _
    | reject => rfl
    | accept a =>
      rw [place,Option.bind_some,Scanner.accept_eq,right]
      rfl

theorem exact (q : ι) {p : Scanner σ α} {s : σ} (ok : p.start = .need s)
    (init : ι → α → τ) (h : Consumer τ β) (xs : Bytes) :
    (reader p init h).finish (.inl (q,s)) xs =
      (p.read xs).bind (fun (a,tail) => h.finish (init q a) tail) := by
  rw [Scanner.read,ok]
  exact change q p init h (.need s) xs

end RCompress.Wire.Handoff

namespace RCompress.Container.Stream.Match
open Wire

abbrev Rows := Nat × Nat × Cursor
abbrev Progress := ((Nat × Carry) × Reg) ⊕ Rows

def listing : Consumer Rows Debt where
  step z b := (input.step z.2.2 b).map (fun next => (z.1,z.2.1,next))
  close z := (input.close z.2.2).bind (finish z.1 z.2.1)

def beginRows (q : Nat × Carry) (repeatAt : Nat) : Rows :=
  (q.1,repeatAt,.boundary q.2)

def stream : Consumer Progress Debt :=
  Handoff.reader number beginRows listing

def openDir (i : Nat) (q : Carry) : Progress := .inl ((i,q),1)

def directory (q : Debt) (i : Nat) (parts : List Bytes) :=
  (beginAt q).bind (fun c => stream.endPackets (openDir i c) parts)

theorem finish_rows (i r : Nat) (z : Cursor) (xs : Bytes) :
    listing.finish (i,r,z) xs = (input.finish z xs).bind (finish i r) := by
  induction xs generalizing z with
  | nil => rfl
  | cons a xs ih =>
    rw [Consumer.first,Consumer.first]
    change ((input.step z a).map (fun next => (i,r,next))).bind _ = _
    cases h : input.step z a with
    | none => rfl
    | some next => exact ih _

theorem stream_iff {i : Nat} {q : Carry} {data : Bytes} {out : Debt} :
    stream.finish (openDir i q) data = some out ↔
      ∃ d : Directory, Directory.Word d data ∧
        (d.entries.foldlM push q).bind (finish i d.repeated) = some out := by
  have first : number.start = .need 1 := rfl
  rw [stream,openDir,Handoff.exact _ first]
  constructor
  · rintro hit
    obtain ⟨⟨r,bs⟩,head,body⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨raw,len,rfl⟩ := numeric.mp head
    change listing.finish (i,r,.boundary q) bs = some out at body
    rw [finish_rows] at body
    obtain ⟨w,yes,last⟩ := Option.bind_eq_some_iff.mp body
    obtain ⟨entries,seq,run⟩ := sequence.mp yes
    exact ⟨⟨r,entries⟩,⟨_,_,len,seq,rfl⟩,by simp [run,last]⟩
  · rintro ⟨d,⟨a,b,len,seq,rfl⟩,hit⟩
    refine Option.bind_eq_some_iff.mpr ⟨(d.repeated,b),numeric.mpr ⟨a,len,rfl⟩,?_⟩
    obtain ⟨t,h,done⟩ := Option.bind_eq_some_iff.mp hit
    change listing.finish (i,d.repeated,.boundary q) b = _
    rw [finish_rows]
    exact Option.bind_eq_some_iff.mpr ⟨t,sequence.mpr ⟨_,seq,h⟩,done⟩

end RCompress.Container.Stream.Match

namespace RCompress.Container.Stream.Match
open Wire

theorem whole (i : Nat) (q : Carry) (xs : Bytes) :
    stream.finish (openDir i q) xs =
    (Directory.parse xs).bind (fun d => (d.entries.foldlM push q).bind (finish i d.repeated)) := by
  apply Option.ext
  intro out
  simp only [stream_iff,Option.bind_eq_some_iff,Directory.parse_iff]

theorem packet (q : Debt) (i : Nat) (parts : List Bytes) :
    directory q i parts = (Directory.parse parts.flatten).bind (fun d => alive (q.announce i d)) := by
  simp only [directory,Consumer.regroup,whole,← matches_debt]
  cases first : beginAt q <;> cases parsed : Directory.parse parts.flatten <;>
    simp only [Option.bind_none,Option.bind_some,announce,first,Option.bind_eq_bind]

theorem complete {d : Directory} {parts : List Bytes} (wire : Directory.Word d parts.flatten)
    (prior : List Entry) (i : Nat) :
    directory (.prior prior.reverse) i parts =
      (removeFront prior d.entries).map (Debt.due i d.repeated) := by
  rw [packet,Directory.parse_iff.mpr wire,Option.bind_some,Debt.announce,List.reverse_reverse]
  cases removeFront prior d.entries <;> rfl

theorem result {q t : Debt} {i : Nat} {parts : List Bytes} :
    directory q i parts = some t ↔
      ∃ d, Directory.Word d parts.flatten ∧ q.announce i d = t ∧ t ≠ .mismatch := by
  rw [packet,Option.bind_eq_some_iff]
  apply exists_congr
  intro d
  rw [Directory.parse_iff]
  apply and_congr_right
  intro _
  cases q.announce i d <;> cases t <;> simp [alive,eq_comm]

theorem scheduled (q : Debt) (i : Nat) (d : Directory) (valid : d.Valid) :
    directory q i [d.put] = alive (q.announce i d) := by
  rw [packet]
  simp [Directory.roundtrip valid]

end RCompress.Container.Stream.Match
