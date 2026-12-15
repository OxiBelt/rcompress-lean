import RCompress.Formats.Gzip.CReachModel

namespace RCompress.Gzip.Resume.Language

theorem at_flags {f : UInt8} (ok : f.toNat < 32) : (beginAt f).Frame := by
  refine ⟨by change 6 < 65536;decide,?_,?_⟩
  · exact Nat.le_of_lt_succ (count_raw f (List.mem_map.mpr
      ⟨_,List.mem_range.mpr ok,UInt8.ofNat_toNat⟩))
  · cases extra : f.toNat.testBit 2 <;>
      simp only [beginAt,stage,entry,extra,Bool.false_eq_true,↓reduceIte]
    refine ⟨Nat.le_refl _,?_⟩
    intro active _
    have check : f.toNat.testBit 1 = true := by
      split at active <;> simp_all
    refine ⟨⟨flagIndex f,⟨[],by decide⟩⟩,?_⟩
    simp [fromEarly,flags_all ok check extra,stage,entry,extra,check]

theorem extend_early {q : Body} {m : Nat} (ok : q.Frame) (stageEq : q.stage = .low m)
    (left : 4 ≤ q.skip) (check : q.crc.isSome = true) (b : UInt8) :
    ∃ e, q.next b = fromEarly e := by
  have low := ok.2.2
  rw [stageEq] at low
  obtain ⟨e,rfl⟩ := low.2 check (by omega)
  have cap : 4 ≤ 6-e.2.rev.length := left
  have small : (e.2.rev++[b]).length < 4 := by simp;omega
  refine ⟨⟨e.1,⟨e.2.rev++[b],small⟩⟩,?_⟩
  simp only [Body.next,fromEarly,ite_eq_right (show ¬6-e.2.rev.length = 0 by omega),
    List.length_append,List.length_singleton,advance,Option.map_some,CRC.append]
  congr 1

end RCompress.Gzip.Resume.Language

namespace RCompress.Gzip.Resume.Language
open Wire

theorem next_frame {q : Body} (ok : q.Frame) (b : UInt8) : (q.next b).Frame := by
  have count := ok.2.1
  have length := ok.1
  have shape := ok.2.2
  by_cases nz : q.skip = 0
  · cases eq : q.stage with
    | low m =>
      simpa [Body.Frame,Body.next,nz,eq,Phase.next,Phase.m] using count
    | high m lo =>
      have small := (sizing lo b).1
      simpa [Body.Frame,Body.next,nz,eq,Phase.next,Phase.m,small] using count
    | strings m =>
      simp only [eq,Phase.m] at count
      simp [Body.Frame,Body.next,nz,eq,Phase.next,Phase.m]
      split <;> omega
  · cases eq : q.stage with
    | strings m =>
      simp only [Body.Frame,Body.next,ite_eq_right nz,eq]
      rw [eq] at count
      exact ⟨by omega,count,trivial⟩
    | high m lo =>
      rw [eq] at shape
      exact False.elim (nz shape)
    | low m =>
      rw [eq] at shape count
      have le : q.skip ≤ 6 := shape.1
      simp only [Body.Frame,Body.next,ite_eq_right nz,eq]
      refine ⟨by omega,count,by omega,?_⟩
      intro active large
      rw [advances] at active
      obtain ⟨e,hit⟩ := extend_early ok eq (by omega) active b
      simp only [Body.next,ite_eq_right nz,eq] at hit
      exact ⟨_,hit⟩

def Supported : State → Prop
  | .need s => s.Valid
  | _ => True

theorem end_ok {q : Body} (h : q.Frame) : Supported (endOf q) := by
  rw [endOf]
  split
  · exact trivial
  next ne => exact ⟨h,ne⟩

theorem step_ok {w : Wait} (ok : w.Valid) (b : UInt8) : Supported (tick w b) := by
  cases w with
  | flags =>
    rw [tick]
    split
    next yes => exact end_ok (at_flags yes)
    next => exact trivial
  | data q =>
    rw [tick]
    split
    · split
      · rw [expect];split <;> exact trivial
      · exact trivial
    · exact end_ok (next_frame ok.1 b)
  | _ => rw [tick,expect];split <;> exact trivial

end RCompress.Gzip.Resume.Language

namespace RCompress.Gzip.Resume.Language
open Wire

theorem feed_ok {s : State} (ok : Supported s) (xs : Bytes) :
    Supported (reader.feed s xs).1 := by
  induction xs generalizing s with
  | nil => exact ok
  | cons b xs ih =>
    cases s with
    | need w => exact ih (step_ok ok b)
    | _ => exact ok

theorem reached_valid {xs : Bytes} {s : Wait} (hit : Reaches xs (.need s)) : s.Valid := by
  have ok : Supported reader.start := trivial
  have h := feed_ok ok xs
  rw [hit] at h
  exact h

theorem waiting_of_live {xs : Bytes} (live : Live xs) :
    ∃ s : Wait, Reaches xs (.need s) := by
  obtain ⟨absent,tail,whole⟩ := live
  have final := (initial _).mpr whole
  rw [Ends,Scanner.continuation] at final
  have now := equivalent xs
  rw [absent,Option.map_none,Scanner.read,Scanner.fromState] at now
  cases step : reader.feed reader.start xs with
  | mk gate r =>
    rw [step] at now final
    cases gate with
    | need w => exact ⟨w,by rw [Reaches,step,Scanner.exhausted step]⟩
    | accept => contradiction
    | reject => simp [Scanner.reject_eq] at final

theorem live_of_reached {xs : Bytes} {s : Wait} (hit : Reaches xs (.need s)) : Live xs :=
  ⟨pending hit,_,(hit.right _).mpr
    (((restores (reached_valid hit)) _).mpr (completed (packCode s)))⟩

theorem reachable {xs : Bytes} : Live xs ↔ ∃ s : Wait, Reaches xs (.need s) :=
  ⟨waiting_of_live,fun ⟨_,hit⟩ => live_of_reached hit⟩

end RCompress.Gzip.Resume.Language

namespace RCompress.Gzip.Resume.Language
open Wire

/-- Checkpoint labels are specified on live inputs only. -/
def store (xs : Bytes) : Code :=
  match (reader.feed reader.start xs).1 with
  | .need w => packCode w
  | _ => .inl (.inl 0)

def rank (xs : Bytes) := codebook.rank (store xs)

theorem saved {xs : Bytes} {w : Wait} (hit : Reaches xs (.need w)) :
    store xs = packCode w := by rw [store,hit]

theorem resume {xs : Bytes} (ok : Live xs) (ys : Bytes) :
    reader.fromState (.need (thaw (rank xs))) ys =
      (readHeader (xs++ys)).map (fun p => ((),p.2)) := by
  obtain ⟨w,hit⟩ := waiting_of_live ok
  rw [rank,saved hit,← equivalent,Scanner.read,Scanner.continuation,hit]
  exact resumed (reached_valid hit) _

theorem decode (c : Code) : store (prefixFor c) = c := by
  rw [saved (reach c),roundtripCode]

theorem character {xs : Bytes} (ok : Live xs) (tail : Bytes) :
    Whole (xs++tail) ↔ Ends (.need (unpackCode (store xs))) tail := by
  obtain ⟨w,hit⟩ := waiting_of_live ok
  rw [saved hit,hit.right]
  exact restores (reached_valid hit) _

end RCompress.Gzip.Resume.Language

namespace RCompress.Gzip.Resume.Language

variable {xs ys : Bytes}

theorem codes (x : Live xs) (y : Live ys) :
    store xs = store ys ↔ Equivalent xs ys := by
  constructor
  · intro eq tail
    rw [character x,character y,eq]
  · intro same
    apply separates
    intro tail
    rw [← character x,← character y]
    exact same tail

theorem ranked (x : Live xs) (y : Live ys) :
    rank xs = rank ys ↔ Equivalent xs ys := by
  rw [← codes x y]
  constructor
  · intro h
    have eq := congrArg codebook.unrank h
    rwa [rank,rank,codebook.decode,codebook.decode] at eq
  · intro h;exact congrArg codebook.rank h

theorem available (i : Nat) (lt : i < codebook.count) :
    ∃ xs, xs.length ≤ 13 ∧ Live xs ∧ rank xs = i := by
  let c := codebook.unrank i
  exact ⟨prefixFor c,witness_length c,actual c,by rw [rank,decode,codebook.encode _ lt]⟩

end RCompress.Gzip.Resume.Language

namespace RCompress.Gzip.Resume.Language

def Fits (k : Nat) := ∃ f : Bytes → Nat, (∀ x, Live x → f x < k) ∧
  ∀ x y, Live x → Live y → f x = f y → Equivalent x y

theorem minimum (k : Nat) : Fits k ↔ 566291572919328 ≤ k := by
  constructor
  · rintro ⟨f,h,e⟩;exact minimum_codes f h e
  · intro size
    rw [← population] at size
    exact ⟨rank,fun xs _ => Nat.lt_of_lt_of_le (codebook.bound (store xs)) size,
      fun _ _ a b => (ranked a b).mp⟩

theorem exact_space :
    Fits 566291572919328 ∧ ¬Fits 566291572919327 := by
  rw [minimum,minimum];decide

end RCompress.Gzip.Resume.Language

namespace RCompress.Gzip.Resume.Language
open Wire

def save : State → Nat
  | .need w => freeze w
  | .accept _ => codebook.count
  | .reject => codebook.count+1

def reload (n : Nat) : State :=
  if n < codebook.count then .need (thaw n)
  else if n = codebook.count then .accept () else .reject

def start := save reader.start

def feed (n : Nat) (xs : Bytes) :=
  let (s,tail) := reader.feed (reload n) xs
  (save s,tail)

def Agrees (s t : State) := ∀ xs, Ends s xs ↔ Ends t xs

theorem safe (n : Nat) : Supported (reload n) := by
  rw [reload]
  split
  · exact unpack_ok _
  · split <;> exact trivial

theorem saved_bound (s : State) : save s < codebook.count+2 := by
  cases s with
  | need w =>
    rw [save,freeze]
    have := codebook.bound (packCode w)
    omega
  | accept => rw [save];omega
  | reject => exact Nat.lt_succ_self _

theorem refresh {s : State} (ok : Supported s) : Agrees s (reload (save s)) := by
  cases s with
  | need w =>
    rw [save,reload,freeze,ite_eq_left (codebook.bound _),thaw,codebook.decode]
    exact restores ok
  | accept u =>
    rw [save,reload,ite_eq_right (Nat.lt_irrefl _),ite_eq_left rfl]
    exact fun _ => Iff.rfl
  | reject =>
    rw [save,reload,ite_eq_right (by omega),ite_eq_right (by omega)]
    exact fun _ => Iff.rfl

end RCompress.Gzip.Resume.Language

namespace RCompress.Gzip.Resume.Language
open Wire

variable {s t : State}

theorem versus (w : Wait) (ok : w.Valid) : ¬Agrees (.need w) .reject := by
  intro eq
  have accepted := ((restores ok) _).mpr (completed (packCode w))
  have := (eq _).mp accepted
  rw [Ends,Scanner.reject_eq] at this
  contradiction

theorem aligned (a : Supported s) (b : Supported t) (eq : Agrees s t) (xs : Bytes) :
    (save (reader.feed s xs).1,(reader.feed s xs).2) =
      (save (reader.feed t xs).1,(reader.feed t xs).2) := by
  induction xs generalizing s t with
  | nil =>
    cases s <;> cases t
    case need.need u v =>
      have same : packCode u = packCode v :=
        separates (fun tail => ((restores a tail).symm.trans (eq tail)).trans (restores b tail))
      simp only [Scanner.feed,save,freeze,same]
    case need.reject => exact False.elim (versus _ a eq)
    case reject.need => exact False.elim (versus _ b (fun z => (eq z).symm))
    all_goals first | rfl | have h := eq [];simp [Ends,Scanner.accept_eq,Scanner.reject_eq] at h
  | cons x xs ih =>
    cases s <;> cases t
    case need.need u v =>
      exact ih (step_ok a x) (step_ok b x) (fun tail => eq (x::tail))
    case need.reject => exact False.elim (versus _ a eq)
    case reject.need => exact False.elim (versus _ b (fun z => (eq z).symm))
    all_goals first | rfl | have h := eq [];simp [Ends,Scanner.accept_eq,Scanner.reject_eq] at h

theorem resume_step {s : State} (ok : Supported s) (xs : Bytes) :
    feed (save s) xs = (save (reader.feed s xs).1,(reader.feed s xs).2) := by
  rw [aligned ok (safe _) (refresh ok)]
  unfold feed
  cases reader.feed (reload (save s)) xs;rfl

theorem concatenation (k : Nat) (xs ys : Bytes) :
    feed k (xs++ys) =
      let (n,rest) := feed k xs
      feed n (rest++ys) := by
  conv => lhs; rw [feed,Scanner.resume]
  have valid := feed_ok (safe k) xs
  generalize h : reader.feed (reload k) xs = res at *
  rcases res with ⟨g,tail⟩
  have first : feed k xs = (save g,tail) := by rw [feed,h]
  rw [first]
  dsimp only at valid ⊢
  rw [resume_step valid]

def result (v : Nat × Bytes) : Option Bytes :=
  if v.1 = codebook.count then some v.2 else none

theorem result_eq (s : State) (rest : Bytes) :
    result (save s,rest) = (Scanner.finish (s,rest)).map Prod.snd := by
  cases s with
  | need w =>
    have different := Nat.ne_of_lt (codebook.bound (packCode w))
    simp [result,save,freeze,different,Scanner.finish]
  | accept => simp [result,save,Scanner.finish]
  | reject => simp [result,save,Scanner.finish]

theorem accepts (xs : Bytes) :
    result (feed start xs) = (readHeader xs).map Prod.snd := by
  have h := congrArg (Option.map Prod.snd) (equivalent xs)
  rw [Scanner.read,Scanner.fromState,Option.map_map] at h
  rw [start,resume_step (show Supported reader.start from trivial),result_eq]
  exact h

theorem bounded (n : Nat) (xs : Bytes) : (feed n xs).1 < codebook.count+2 := by
  rw [feed]
  cases reader.feed (reload n) xs
  exact saved_bound _

end RCompress.Gzip.Resume.Language
