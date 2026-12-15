import RCompress.Formats.Container.VarintUnion

namespace RCompress.Wire.Varint.Stream.Relay
open Terminal (Cell)

/-- Trusted word path. Check an external checkpoint with openWord
    before reuse. The terminal output requires no digit expansion. -/
def transfer (u : Word.Reg) (b : UInt8) : Cell :=
  if b.toNat < 128 then Terminal.closeWord u b
  else if u.toNat < 2^56 then bias (BitVec.ofNat 57 (Word.insert u b).toNat)
  else 0

def start : Cell := bias 1

def feed (q : Cell) : Bytes → Cell × Bytes
  | [] => (q,[])
  | b::bs => if slot q then feed (transfer (inner q) b) bs else (q,b::bs)

def calls (q : Cell) : Bytes → Nat
  | [] => 0
  | b::bs => if slot q then calls (transfer (inner q) b) bs + 1 else 0

def result (p : Cell × Bytes) : Option (Cell × Bytes) :=
  if p.1 = 0 ∨ slot p.1 then none else some p

variable {a : Bytes} {s : Status}

theorem move (ok : Pending a) (b : UInt8) :
    transfer (Word.save a) b = pack (Stream.step a b) ∧ Legal (Stream.step a b) := by
  rw [transfer,Stream.step]
  split
  next lo =>
    have yes : field.accepts (value a b.toNat) (a++[b]) :=
      ⟨(stopped ok.1 lo).mpr ⟨rfl,rfl⟩,by simp;have := ok.2;omega⟩
    exact ⟨by rw [Terminal.final ok lo,pack,List.length_append,List.length_singleton],yes⟩
  next hi =>
    simp only [Word.saved ok,Word.can_grow]
    split
    next enough =>
      have high := Nat.le_of_not_gt hi
      exact ⟨by rw [pack,Word.insert_value ok,Word.advance high];rfl,
        more ok.1 high,by simpa using enough⟩
    next => exact ⟨rfl,trivial⟩

theorem trace (ok : Legal s) (xs : Bytes) :
    feed (pack s) xs = (Stream.scanner.feed s xs).map pack id ∧
    calls (pack s) xs = Stream.scanner.calls s xs ∧ Legal (Stream.scanner.feed s xs).1 := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,rfl,ok⟩
  | cons b bs ih =>
    cases s with
    | need a =>
      have ⟨moveEq,good⟩ := move (a := a) ok b
      have ⟨_,yes,r⟩ := hot (Word.save a)
      rw [feed,calls,pack,ite_eq_left yes,ite_eq_left yes,r,moveEq]
      have ⟨sim,work,next⟩ := ih good
      exact ⟨sim,congrArg (·+1) work,next⟩
    | reject => exact ⟨by rw [feed];rfl,by rw [calls];rfl,ok⟩
    | accept x =>
      obtain ⟨n,raw⟩ := x
      have ⟨_,no⟩ := cold (Terminal.admitted (show field.accepts n raw from ok))
      rw [feed,calls,pack,no]
      exact ⟨rfl,rfl,ok⟩

theorem resume (q : Cell) (xs ys : Bytes) :
    feed q (xs++ys) = let p := feed q xs; feed p.1 (p.2++ys) := by
  induction xs generalizing q with
  | nil => rfl
  | cons b bs ih =>
    rw [List.cons_append,feed,feed]
    split
    · exact ih _
    · simp only
      rw [List.cons_append,feed,ite_eq_right (by assumption)]

end RCompress.Wire.Varint.Stream.Relay

namespace RCompress.Wire.Varint.Stream.Relay
open Terminal (Cell)

def convert (x : Result × Bytes) := (Terminal.encode x.1.2.length x.1.1,x.2)

theorem atEnd {s : Status} (ok : Legal s) (tail : Bytes) :
    result (pack s,tail) = (Scanner.finish (s,tail)).map convert := by
  cases s with
  | reject => rfl
  | need a =>
    have h := hot (Word.save a)
    simp [result,pack,h.2.1,Scanner.finish]
  | accept z =>
    rcases z with ⟨n,raw⟩
    have ⟨nz,no⟩ := cold (Terminal.admitted (show field.accepts n raw from ok))
    simp [result,pack,no,Scanner.finish,convert]
    exact nz

theorem atInput (xs : Bytes) :
    result (feed start xs) = (scanner.read xs).map convert := by
  have ⟨eq,_,ok⟩ := trace (s := .need []) start_ok xs
  change feed start xs = (Stream.scanner.feed Stream.scanner.start xs).map pack id at eq
  change Legal (Stream.scanner.feed Stream.scanner.start xs).1 at ok
  rw [eq,Scanner.read,Scanner.fromState]
  exact atEnd ok _

theorem accepts {xs tail : Bytes} {q : Cell} :
    result (feed start xs) = some (q,tail) ↔
      Terminal.admissible q ∧ xs = (Terminal.read q).2 ++ tail := by
  rw [atInput,Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨⟨n,bs⟩,rest⟩,valid,eq⟩
    obtain ⟨h,rfl⟩ := Stream.read_iff.mp valid
    cases eq
    exact ⟨Terminal.admitted h,by simp [Terminal.recover h]⟩
  · rintro ⟨ok,rfl⟩
    obtain ⟨legal,same⟩ := (Terminal.valid q).mp ok
    exact ⟨_,Stream.read_iff.mpr ⟨legal,rfl⟩,by simp [convert,same]⟩

theorem nine (xs : Bytes) :
    calls start xs ≤ min xs.length 9 ∧ calls start xs + (feed start xs).2.length = xs.length := by
  obtain ⟨eq,m,_⟩ := trace (s := Stream.scanner.start) start_ok xs
  change calls (pack scanner.start) xs ≤ _ ∧
    calls (pack scanner.start) xs + (feed (pack scanner.start) xs).2.length = _
  rw [m,eq]
  exact ⟨Stream.nine xs,Scanner.cost ..⟩

theorem overflow {xs : Bytes} (high : High xs) (len : xs.length = 9) (tail : Bytes) :
    feed start (xs++tail) = (0,tail) := by
  have eq := (trace (s := scanner.start) start_ok (xs++tail)).1
  rw [nine_high high len] at eq
  exact eq

def packets (q : Cell) : List Bytes → Cell × Bytes
  | [] => (q,[])
  | x::xs =>
    let p := feed q x
    if slot p.1 then packets p.1 xs else (p.1,p.2++xs.flatten)

theorem regroup (q : Cell) (parts : List Bytes) : packets q parts = feed q parts.flatten := by
  induction parts generalizing q with
  | nil => rfl
  | cons x xs ih =>
    rw [packets,List.flatten_cons,resume]
    have endCase (q : Cell) (x : Bytes) : slot (feed q x).1 → (feed q x).2 = [] := by
      induction x generalizing q with
      | nil => intro; rfl
      | cons b bs ih =>
        rw [feed]
        split
        · exact ih _
        · simp only;intro h;contradiction
    dsimp only
    split
    next active => rw [endCase _ _ active,List.nil_append,ih]
    next stop =>
      generalize (feed q x).2++xs.flatten = rest
      cases rest with
      | nil => rfl
      | cons => rw [feed,ite_eq_right stop]

end RCompress.Wire.Varint.Stream.Relay

namespace RCompress.Wire.Varint.Stream.Relay
open Terminal (Cell)

theorem reachable (s : Status) : Legal s ↔ ∃ xs, scanner.feed scanner.start xs = (s,[]) := by
  constructor
  · intro ok
    cases s with
    | need a => exact ⟨a,Stream.reachable.mpr ⟨ok,rfl,rfl⟩⟩
    | reject =>
      have high : High (List.replicate 9 128) := by
        intro b h
        rw [(List.mem_replicate.mp h).2]
        decide
      exact ⟨_,nine_high high List.length_replicate []⟩
    | accept x =>
      obtain ⟨n,a⟩ := x
      have hit : scanner.read a = some ((n,a),[]) :=
        Stream.read_iff.mpr ⟨ok,(List.append_nil a).symm⟩
      rw [Scanner.read,Scanner.fromState] at hit
      refine ⟨a,?_⟩
      rcases h : scanner.feed scanner.start a with ⟨(_|_|_),_⟩ <;>
        rw [h,Scanner.finish] at hit <;> cases hit
      rfl
  · rintro ⟨xs,h⟩
    have live := (trace (s := scanner.start) start_ok xs).2.2
    rw [h] at live
    exact live

theorem checkpoints (q : Cell) : (openWord q).isSome ↔ ∃ xs, feed start xs = (q,[]) := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨s,yes⟩
    obtain ⟨ok,rfl⟩ := (closed ..).mp yes
    obtain ⟨xs,eq⟩ := (reachable s).mp ok
    have packed := (trace (s := scanner.start) start_ok xs).1
    rw [eq] at packed
    exact ⟨xs,packed⟩
  · rintro ⟨xs,hit⟩
    have ⟨packed,_,live⟩ := trace (s := scanner.start) start_ok xs
    have eq : pack (scanner.feed scanner.start xs).1 = q :=
      congrArg Prod.fst (packed.symm.trans hit)
    exact ⟨_,(closed ..).mpr ⟨live,eq⟩⟩

end RCompress.Wire.Varint.Stream.Relay
