import RCompress.Formats.Container.DirectoryPrice

namespace RCompress.Container.Placement
open SelfSize

theorem moving_fit {a b : Nat} (le : a ≤ b) (rows : List Entry)
    (ok : ∀ e ∈ rows.map (relocate b), e.Valid) :
    ∀ e ∈ rows.map (relocate a), e.Valid := by
  intro e mem
  obtain ⟨v,hit,rfl⟩ := List.mem_map.mp mem
  have both := ok (relocate b v) (List.mem_map_of_mem hit)
  exact ⟨Nat.lt_of_le_of_lt (Nat.add_le_add_left le v.ptr) both.1,both.2⟩

theorem legal_below {a b : Nat} (le : a ≤ b) (t : Template)
    (valid : (shifted t b).Valid) : (shifted t a).Valid := by
  simp only [shifted,Directory.Valid,List.forall_mem_append] at valid ⊢
  refine ⟨?_,valid.2.1,moving_fit le t.later valid.2.2⟩
  cases h : t.moves <;> simp [h] at valid ⊢ <;> omega

theorem later_mono {a b : Nat} (le : a ≤ b) (xs : List Entry) :
    ((xs.map (relocate a)).map rowBytes).sum ≤ ((xs.map (relocate b)).map rowBytes).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (Nat.add_le_add_right (mono (Nat.add_le_add_left le x.ptr)) _) ih

theorem body_mono {a b : Nat} (le : a ≤ b) (t : Template) :
    payload (shifted t a) ≤ payload (shifted t b) := by
  simp only [payload,shifted,List.map_append,List.sum_append]
  refine Nat.add_le_add (Nat.add_le_add_left (mono ?_) _)
    (Nat.add_le_add_left (later_mono le _) _)
  split <;> omega

theorem writable_below {a b : Nat} (le : a ≤ b) (t : Template)
    (ok : Chunk.Writable (target t b)) : Chunk.Writable (target t a) := by
  refine ⟨legal_below le t ok.1,?_⟩
  have cap := ok.2
  rw [target,body_length] at cap ⊢
  exact Nat.lt_of_le_of_lt (body_mono le t) cap

end RCompress.Container.Placement

namespace RCompress.Container.Placement
open SelfSize Wire ByteGrammar

variable {e : Entry} {d : Directory} {bs : Bytes}

theorem entry_bound (ok : Entry.parser.accepts e bs) : rowBytes e ≤ bs.length := by
  obtain ⟨p,a,b,h,sub,rfl⟩ := ok
  obtain ⟨head,raw,rfl⟩ := bind_pure.mp sub
  obtain ⟨z,len,rfl⟩ := blob_iff.mp raw
  have left : width p ≤ a.length := Varint.shortest h.1
  have right : width head.length ≤ z.length := Varint.shortest len.1
  simp only [rowBytes,fixedBytes,List.length_append]
  omega

theorem rows_bound {xs : List Entry} (ok : Sequence Entry.parser xs bs) :
    (xs.map rowBytes).sum ≤ bs.length := by
  induction ok with
  | nil => exact Nat.le_refl _
  | cons entry _ ih =>
    rw [List.map_cons,List.sum_cons,List.length_append]
    exact Nat.add_le_add (entry_bound entry) ih

theorem piece_bound (ok : Piece.Word (.directory d) bs) : payload d ≤ bs.length := by
  cases ok with
  | directory hit =>
    obtain ⟨a,b,first,rest,rfl⟩ := hit
    have left : width d.repeated ≤ a.length := Varint.shortest first.1
    have right := rows_bound rest
    rw [payload,List.length_cons,List.length_append]
    omega

theorem chunk_bound {c : Chunk} (ok : Chunk.Word c bs) (eq : c.value = .directory d) :
    Chunk.Writable (.directory d) ∧ span d ≤ bs.length := by
  obtain ⟨len,raw,word,size,rfl⟩ := ok
  rw [eq] at word
  have part := piece_bound word
  have upper := (Varint.bound len).1
  have left : width c.payloadSize ≤ c.lengthField.length := Varint.shortest len.1
  have le := mono (show payload d ≤ c.payloadSize by omega)
  rw [Chunk.Writable,body_length,span,List.length_append]
  exact ⟨⟨word.valid,by omega⟩,by omega⟩

end RCompress.Container.Placement

namespace RCompress.Container.Placement

theorem necessity {t : Template} {xs : Bytes} (legal : Spans t xs) :
    Chunk.Writable (target t (solve t)) ∧ solve t ≤ xs.length := by
  obtain ⟨c,ok,eq⟩ := legal
  obtain ⟨can,bound⟩ := chunk_bound ok eq
  have le : solve t ≤ xs.length := no_smaller (t := t) (y := xs.length) can.1
    (by rw [target,span_eq];exact bound)
  exact ⟨writable_below le _ can,le⟩

theorem witness {t : Template} (ok : Chunk.Writable (target t (solve t))) :
    Spans t (Chunk.put (target t (solve t))) := by
  refine ⟨_,Chunk.parser_iff.mp (Chunk.written ok),?_⟩
  rw [exact_span (t := t) ok.1]
  rfl

theorem feasible (t : Template) :
    (∃ xs, Spans t xs) ↔ Chunk.Writable (target t (solve t)) :=
  ⟨fun ⟨_,h⟩ => (necessity h).1,fun h => ⟨_,witness h⟩⟩

end RCompress.Container.Placement

namespace RCompress.Container.Placement

def valid (d : Directory) : Bool :=
  d.repeated < 2^63 && d.entries.all (fun e => e.ptr < 2^63 && e.head.length < 2^63) &&
    payload d < 2^63

def atSize (t : Template) (n : Nat) : Option Directory :=
  let d := shifted t n
  if valid d then some d else none

def choose (t : Template) := atSize t (solve t)

def write (t : Template) : Option Bytes :=
  (choose t).map fun d => Chunk.put (.directory d)

end RCompress.Container.Placement

namespace RCompress.Container.Placement

variable {d : Directory} {t : Template} {xs : Bytes}

theorem valid_iff : valid d ↔ Chunk.Writable (.directory d) := by
  rw [Chunk.Writable,body_length]
  simp [valid,Piece.Valid,Directory.Valid,Entry.Valid,List.all_eq_true]

theorem chosen : choose t = some d ↔
    Chunk.Writable (.directory d) ∧ d = shifted t (solve t) := by
  simp only [choose,atSize]
  split
  next yes =>
    constructor
    · rintro h;cases h;exact ⟨valid_iff.mp yes,rfl⟩
    · rintro ⟨_,rfl⟩;rfl
  next no =>
    constructor
    · intro h;contradiction
    · rintro ⟨ok,rfl⟩;exact (no (valid_iff.mpr ok)).elim

theorem optimal (hit : write t = some xs) :
    Spans t xs ∧ xs.length = solve t ∧ ∀ ys, Spans t ys → xs.length ≤ ys.length := by
  obtain ⟨d,got,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨ok,rfl⟩ := chosen.mp got
  have len := exact_span (t := t) ok.1
  exact ⟨witness ok,len,fun _ h => Nat.le_trans (Nat.le_of_eq len) (necessity h).2⟩

theorem impossible : write t = none ↔ ∀ xs, ¬Spans t xs := by
  constructor
  · intro no xs h
    have ok : choose t = some (shifted t (solve t)) := chosen.mpr ⟨(necessity h).1,rfl⟩
    simp [write,ok] at no
  · intro noneValid
    cases h : write t with
    | none => rfl
    | some xs => exact (noneValid _ (optimal h).1).elim

end RCompress.Container.Placement

namespace RCompress.Container.Placement.Variants
open Wire

def number (wide : Bool) (n : Nat) : Bytes :=
  let xs := Varint.put n
  if wide && xs.length < 9 then
    xs.dropLast ++ [xs.getLast?.getD 0 + 128,0]
  else xs

def spell (mask : Nat) (d : Directory) : Bytes :=
  let data := [9] ++ number (mask.testBit 0) d.repeated ++
    (d.entries.flatMap fun e => number (mask.testBit 1) e.ptr ++
      number (mask.testBit 2) e.head.length ++ e.head)
  number (mask.testBit 3) data.length ++ data

def hit (t : Template) (xs : Bytes) : Bool :=
  match Chunk.parser.all xs with
  | some c => c.value == target t xs.length
  | none => false

def samples : List (String × Template) :=
  [("ambiguous",Trials.selfConsistent),("empty",⟨[],[],0,false⟩),
   ("nested",Trials.shape 1 4 32 true),("short",Trials.shape 1 2 16 false),
   ("mixed",⟨[Trials.row 5],[Trials.row 116],5,false⟩),
   ("boundary",Trials.shape 2 2 17 true),
   ("top",⟨[],[Trials.row (2^63-64)],0,false⟩),
   ("past",⟨[Trials.row (2^63-1)],[],0,false⟩),
   ("cross",⟨[],[Trials.row (2^63-8)],0,false⟩),
   ("repeat",⟨[],[],2^63-6,true⟩),
   ("invalid",⟨[Trials.row (2^63)],[],0,false⟩)]

end RCompress.Container.Placement.Variants
