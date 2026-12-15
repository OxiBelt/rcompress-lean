import RCompress.Formats.Container.FusedRetention

namespace RCompress.Container.Stream.Forecast
open Wire ByteGrammar

/-- Return the first possible byte after this advertised record. -/
def next (cap : Nat) (e : Entry) : Option Nat := do
  let (n,k,header) ← Varint.field.run e.head
  if header.length ≤ n ∧ n ≤ cap then
    let _ ← Header.parser.all header
    return e.ptr + (k+n)
  else none

def check (cap : Nat) : Nat → List Entry → Bool
  | _,[] => true
  | i,e::es =>
    if i ≤ e.ptr then (next cap e).any (fun j => check cap j es)
    else false

variable {cap i j : Nat} {e : Entry}

theorem ok_iff {es : List Entry} :
    check cap i (e::es) ↔ i ≤ e.ptr ∧ ∃ k, next cap e = some k ∧ check cap k es := by
  by_cases yes : i ≤ e.ptr <;> simp [check,yes,Option.any_eq_true]

theorem earlier {es : List Entry} (low : i ≤ j) (ok : check cap j es) : check cap i es := by
  cases es with
  | nil => rfl
  | cons e es =>
    obtain ⟨le,after⟩ := ok_iff.mp ok
    exact ok_iff.mpr ⟨Nat.le_trans low le,after⟩

theorem found {c : Chunk} {xs : Bytes} (fit : c.payloadSize ≤ cap)
    (raw : Chunk.Word c xs) (hit : Located.entry ⟨i,c⟩ = some e) :
    e.ptr = i ∧ next cap e = some (i+c.size) := by
  unfold Located.entry at hit
  dsimp only at hit
  split at hit
  next h a b content =>
    cases hit
    obtain ⟨eq,header⟩ := Chunk.content_prefix raw content
    have size := raw.length
    rw [eq,List.length_append,List.length_append,Chunk.size] at size
    refine ⟨rfl,?_⟩
    have short : a.length ≤ c.payloadSize := by omega
    simp [next,ByteGrammar.emit raw.1,short,fit,all_iff.mpr header,Chunk.size]
  next => contradiction

theorem necessary {cs : List Chunk} {xs : Bytes} (seq : Sequence Chunk.parser cs xs)
    (ok : Admitted cap cs) (i : Nat) :
    check cap i ((locate i cs).filterMap Located.entry) := by
  induction seq generalizing i with
  | nil => rfl
  | @cons c a cs tail raw _ ih =>
    obtain ⟨fit,more⟩ := List.forall_mem_cons.mp ok
    have rest := ih more (i+c.size)
    rw [locate,List.filterMap_cons]
    cases hit : Located.entry ⟨i,c⟩ with
    | none => exact earlier (Nat.le_add_right ..) rest
    | some x =>
      obtain ⟨ptr,endAt⟩ := found fit (Chunk.parser_iff.mp raw) hit
      exact ok_iff.mpr ⟨Nat.le_of_eq ptr.symm,_,endAt,rest⟩

end RCompress.Container.Stream.Forecast

namespace RCompress.Container.Stream.Forecast
open Wire ByteGrammar

def Realizable (cap i : Nat) (es : List Entry) :=
  ∃ chunks data, Sequence Chunk.parser chunks data ∧ Admitted cap chunks ∧
    (locate i chunks).filterMap Located.entry = es

variable {es : List Entry} {cap i j : Nat} {e : Entry}

theorem pad (ok : Realizable cap (i+1) es) : Realizable cap i es := by
  obtain ⟨cs,xs,seq,fit,same⟩ := ok
  let c := Chunk.mk [0] 0 (.padding 0)
  have raw : Chunk.parser.accepts c [0] :=
    Chunk.parser_iff.mpr ⟨⟨Varint.Spells.stop 0 (by decide),by decide⟩,[],.padding 0,rfl,rfl⟩
  exact ⟨c::cs,_,Sequence.cons raw seq,List.forall_mem_cons.mpr ⟨Nat.zero_le _,fit⟩,same⟩

theorem gaps (le : i ≤ j) (ok : Realizable cap j es) : Realizable cap i es := by
  induction le with
  | refl => exact ok
  | step _ ih => exact ih (pad ok)

theorem record (hit : next cap e = some j) (tail : Realizable cap j es) :
    Realizable cap e.ptr (e::es) := by
  obtain ⟨rest,body,seq,valid,same⟩ := tail
  rw [next] at hit
  obtain ⟨⟨n,k,head⟩,num,ok⟩ := Option.bind_eq_some_iff.mp hit
  dsimp only at ok
  split at ok
  next ready =>
    obtain ⟨h,header,done⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨field,fieldOk,len,spell⟩ := run_iff.mp num
    cases done
    let data := List.replicate (n-head.length) (0 : UInt8)
    let c := Chunk.mk field n (.content h head data)
    have raw : Chunk.parser.accepts c (field++(head++data)) := by
      refine Chunk.parser_iff.mpr ⟨fieldOk,_,Piece.Word.content data (all_iff.mp header),?_,rfl⟩
      change (head++data).length = n
      rw [List.length_append,show data.length = n-head.length from List.length_replicate]
      omega
    have size : c.size = k+n := congrArg (·+n) len
    have present : Located.entry ⟨e.ptr,c⟩ = some e := by
      change some (Entry.mk e.ptr (field++head)) = some e
      rw [← spell]
    refine ⟨c::rest,_,Sequence.cons raw seq,List.forall_mem_cons.mpr ⟨ready.2,valid⟩,?_⟩
    rw [locate,List.filterMap_cons,present,size,same]
  next => contradiction

theorem possible (yes : check cap i es) : Realizable cap i es := by
  induction es generalizing i with
  | nil => exact ⟨[],[],.nil,by intro _ h;contradiction,rfl⟩
  | cons e es ih =>
    obtain ⟨le,k,next,after⟩ := ok_iff.mp yes
    exact gaps le (record next (ih after))

theorem exact : check cap i es ↔ Realizable cap i es := by
  refine ⟨possible,?_⟩
  rintro ⟨cs,bytes,seq,ok,rfl⟩
  exact necessary seq ok i

end RCompress.Container.Stream.Forecast

namespace RCompress.Container.Stream.Forecast
open Wire

theorem suffix {cs : List Located} {rows : List Entry} {i rep : Nat} {echo : Option Nat}
    (ok : ((cs.foldl Debt.step (.due i rep rows)).check echo).isSome) :
    cs.filterMap Located.entry = rows := by
  induction cs generalizing rows with
  | nil =>
    cases rows with
    | nil => rfl
    | cons => contradiction
  | cons x cs ih =>
    rw [List.foldl_cons,Debt.step] at ok
    rw [List.filterMap_cons]
    cases e : x.entry with
    | none =>
      rw [e] at ok
      cases hit : x.directory with
      | none => rw [hit] at ok;exact ih ok
      | some d =>
        rw [hit] at ok
        change ((cs.foldl Debt.step .mismatch).check echo).isSome at ok
        rw [Debt.absorbing] at ok
        contradiction
    | some a =>
      rw [e] at ok
      change ((cs.foldl Debt.step
        (Debt.reconcile i rep (removeFront [a] rows))).check echo).isSome at ok
      cases h : removeFront [a] rows with
      | none =>
        rw [h,Debt.reconcile,Debt.absorbing] at ok
        contradiction
      | some rest =>
        rw [h,Debt.reconcile] at ok
        rw [removeFront_iff.mp h]
        exact congrArg (List.cons _) (ih ok)

def possibleAt (cap pos : Nat) : Debt → Bool
  | .due _ _ rows => check cap pos rows
  | _ => true

theorem must {cs : List Chunk} {xs : Bytes} {cap i n : Nat} {z : LayoutState} {p : Profile}
    (seq : ByteGrammar.Sequence Chunk.parser cs xs) (allowed : Admitted cap cs)
    (endOk : LayoutState.accept n ((locate i cs).foldl (LayoutState.step p) z)) :
    possibleAt cap i z.pending := by
  cases z with
  | compact => rfl
  | extended code tail debt =>
    cases debt with
    | prior | mismatch => rfl
    | due pos rep es =>
      rw [LayoutState.extended_fold,LayoutState.accept,Bool.and_eq_true,
        LayoutState.validEnd,Option.any_eq_true] at endOk
      obtain ⟨_,_,yes,_⟩ := endOk
      have e := suffix (Option.isSome_iff_exists.mpr ⟨_,yes⟩)
      change check cap i es
      rw [← e]
      exact necessary seq allowed i

end RCompress.Container.Stream.Forecast

namespace RCompress.Container.Stream.Forecast
open Wire

def boundary (cap : Nat) : Fused.Packet → Bool
  | .active (.boundary (i,layout,_)) => possibleAt cap i layout.pending
  | _ => true

def checking : Fused.Packet → Bool
  | .active (.body _ _ _ _ ⟨0,.special _⟩) => true
  | _ => false

variable {p : Policy} {s : Brotli.Standard} {k cap : Nat} {z : Fused.Packet}
    {xs : Bytes} {out : Archive × Nat}

theorem needed (hit : (Fused.driver p s k cap).finish z xs = some out) : boundary cap z := by
  cases z with
  | header => rfl
  | active q =>
    cases q with
    | invalid | length | body => rfl
    | boundary u =>
      obtain ⟨i,a,t⟩ := u
      rw [Fused.packets,Fused.one] at hit
      obtain ⟨⟨n,last⟩,raw,close⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨_,cs,words,admitAll,walk⟩ := send_iff.mp raw
      change (locate i cs).foldlM (Extraction.driver p s k).push (a,t) = some last at walk
      rw [Extraction.driver,Sink.lockstep] at walk
      obtain ⟨after,done,more⟩ := Option.bind_eq_some_iff.mp walk
      obtain ⟨r,_,rfl⟩ := Option.map_eq_some_iff.mp more
      change (if LayoutState.accept n after then _ else none) = some out at close
      split at close
      next yes =>
        rw [LayoutState.passed p.profile a _ done] at yes
        exact must words admitAll yes
      next => contradiction

def driver (p : Policy) (s : Brotli.Standard) (k cap : Nat) :=
  let base := Fused.driver p s k cap
  {base with step := fun q b =>
    (base.step q b).bind fun t =>
      if checking q then (if boundary cap t then some t else none) else some t}

theorem same (p : Policy) (s : Brotli.Standard) (k cap : Nat) (z : Fused.Packet) (xs : Bytes) :
    (driver p s k cap).finish z xs = (Fused.driver p s k cap).finish z xs := by
  induction xs generalizing z with
  | nil => rfl
  | cons b xs ih =>
    rw [Consumer.first,Consumer.first]
    let old := Fused.driver p s k cap
    change ((old.step z b).bind _).bind _ = (old.step z b).bind _
    cases h : old.step z b with
    | none => rfl
    | some t =>
      simp only [Option.bind_some]
      split
      · split
        · exact ih t
        next bad =>
          cases e : old.finish t xs with
          | none => rfl
          | some a => exact False.elim (bad (needed e))
      · exact ih t

def decode (p : Policy) (s : Brotli.Standard) (k cap : Nat) (parts : List Bytes) :=
  (driver p s k cap).endPackets (.header Frame.signature) parts

theorem equivalent (p : Policy) (s : Brotli.Standard) (k cap : Nat) (parts : List Bytes) :
    decode p s k cap parts = Extraction.decode p s k cap parts := by
  rw [← Fused.exact,decode,Fused.decode,Consumer.regroup,Consumer.regroup,same]

end RCompress.Container.Stream.Forecast
