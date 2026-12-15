import RCompress.Formats.Gzip.HeaderPacking

namespace RCompress.Gzip.Resume.Language.Poll

def duration : Wait → Nat
  | .first => 10
  | .second => 9
  | .method => 8
  | .flags => 7
  | .data q => q.minimum
  | .last _ => 1

def Opens (w : Wait) (n : Nat) :=
  (∃ ys, Ends (.need w) ys ∧ ys.length = n) ∧
    ∀ xs, Ends (.need w) xs → n ≤ xs.length

theorem leading (i : Fin 4) : Opens (startState i) (10-i.val) := by
  have h : Reaches (([31,139,8] : Bytes).take i.val) (.need (startState i)) :=
    reach (.inl (.inl i))
  refine ⟨⟨magicWord i,(matches_magic ..).mpr rfl,by simp [magicWord]⟩,?_⟩
  intro xs valid
  obtain ⟨header,_,eq⟩ := present.mp ((h.right _).mpr valid)
  have le := header_min header
  rw [← eq,List.length_append,List.length_take] at le
  simp only [List.length_cons,List.length_nil] at le
  omega

theorem exact {w : Wait} (ok : w.Valid) : Opens w (duration w) := by
  cases w with
  | first => exact leading 0
  | second => exact leading 1
  | method => exact leading 2
  | flags => exact leading 3
  | last b =>
    exact ⟨⟨[b],(only_last ..).mpr rfl,rfl⟩,fun ys done =>
      by rw [(only_last ..).mp done];exact Nat.le_refl _⟩
  | data q =>
    have wait : q.Waiting := ok.2
    exact ⟨⟨_,(waiting wait _).mpr (done q),precise q⟩,
      fun xs hit => least ((waiting wait xs).mp hit)⟩

theorem positive {w : Wait} (ok : w.Valid) : 0 < duration w := by
  obtain ⟨⟨ys,hit,eq⟩,_⟩ := Poll.exact ok
  cases ys with
  | nil => simp [Ends] at hit
  | cons => rw [← eq,List.length_cons];omega

end RCompress.Gzip.Resume.Language.Poll

namespace RCompress.Gzip.Resume.Language.Poll

def distance (xs : Bytes) :=
  match (reader.feed reader.start xs).1 with
  | .need w => duration w
  | _ => 0

theorem available {xs : Bytes} (ok : Live xs) :
    0 < distance xs ∧
    (∃ ys, Whole (xs++ys) ∧ ys.length = distance xs) ∧
    ∀ ys, Whole (xs++ys) → distance xs ≤ ys.length := by
  obtain ⟨w,hit⟩ := waiting_of_live ok
  have state := reached_valid hit
  obtain ⟨⟨ys,done,eq⟩,min⟩ := Poll.exact state
  rw [distance,hit]
  exact ⟨positive state,⟨_,(hit.right _).mpr done,eq⟩,
    fun _ found => min _ ((hit.right _).mp found)⟩

theorem live {xs ys : Bytes} (endAt : Whole (xs++ys)) (extra : ys ≠ []) : Live xs := by
  refine ⟨?_,ys,endAt⟩
  cases hit : readHeader xs with
  | none => rfl
  | some p =>
    obtain ⟨h,tail⟩ := p
    obtain ⟨good,eq⟩ := read_iff.mp hit
    have valid : readHeader (xs++ys) = some (h,tail++ys) :=
      read_iff.mpr ⟨good,by rw [eq,List.append_assoc]⟩
    obtain ⟨_,whole⟩ := endAt
    rw [whole] at valid
    exact False.elim (extra (List.append_eq_nil_iff.mp
      (Prod.mk.inj (Option.some.inj valid)).2.symm).2)

theorem before_end {h : Bytes} {i : Nat} (whole : Whole h) (short : i < h.length) :
    Live (h.take i) :=
  live (ys := h.drop i) (by rw [List.take_append_drop];exact whole)
    (List.ne_nil_of_length_pos (by rw [List.length_drop];omega))

end RCompress.Gzip.Resume.Language.Poll

namespace RCompress.Gzip.Resume.Language.Poll

def Safe (pre : Bytes) (n a : Nat) := ∀ xs, Whole (pre++xs) → n ≤ xs.length + a

theorem safe_iff {xs : Bytes} (ok : Live xs) (n a : Nat) :
    Safe xs n a ↔ n ≤ distance xs + a := by
  obtain ⟨_,⟨ys,done,len⟩,le⟩ := available ok
  exact ⟨fun all => by rw [← len];exact all ys done,
    fun use tail hit => Nat.le_trans use (Nat.add_le_add_right (le tail hit) _)⟩

theorem later {h : Bytes} {i j : Nat} (endAt : Whole h)
    (le : i ≤ j) (lt : j < h.length) :
    i + distance (h.take i) ≤ j + distance (h.take j) := by
  obtain ⟨_,⟨suffix,hit,size⟩,_⟩ := available (before_end endAt lt)
  let gap := (h.take j).drop i
  have eq : h.take i ++ gap = h.take j := by
    have t := List.take_append_drop i (h.take j)
    rwa [List.take_take,Nat.min_eq_left le] at t
  have done : Whole (h.take i ++ (gap++suffix)) := by
    rw [← List.append_assoc,eq];exact hit
  have reach := (available (before_end endAt (Nat.lt_of_le_of_lt le lt))).2.2 _ done
  have len : gap.length = j-i := by
    unfold gap;rw [List.length_drop,List.length_take];omega
  rw [List.length_append,len,size] at reach
  omega

end RCompress.Gzip.Resume.Language.Poll

namespace RCompress.Gzip.Resume.Language.Poll

structure Budget where
  cap : Nat
  extra : Nat
  pos : 0 < cap
  deriving Repr

def Budget.limit (q : Budget) (d : Nat) := min q.cap (max 1 d + q.extra)
def request (q : Budget) (h : Bytes) (i : Nat) := q.limit (distance (h.take i))

theorem progress (q : Budget) (d : Nat) : 0 < q.limit d := by
  have := q.pos;unfold Budget.limit;omega

variable {i j k : Nat} {h : Bytes} {q : Budget}

theorem exact_limit (endAt : Whole h) (short : i < h.length) :
    k ≤ request q h i ↔ k ≤ q.cap ∧ Safe (h.take i) k q.extra := by
  have openState := before_end endAt short
  rw [safe_iff openState,request,Budget.limit,Nat.max_eq_right (available openState).1,Nat.le_min]

theorem monotone (q : Budget) (endAt : Whole h) (le : i ≤ j) (lt : j < h.length) :
    i + request q h i ≤ j + request q h j := by
  have a := (available (before_end endAt (Nat.lt_of_le_of_lt le lt))).1
  have b := (available (before_end endAt lt)).1
  have := later endAt le lt
  unfold request Budget.limit
  omega

inductive Schedule (q : Budget) (h : Bytes) : Nat → List Nat → Prop where
  | done {i : Nat} : h.length ≤ i → Schedule q h i []
  | poll {i k : Nat} {rest : List Nat} : i < h.length → 0 < k → k ≤ q.cap → Safe (h.take i) k q.extra →
      Schedule q h (i+k) rest → Schedule q h i (k::rest)

theorem no_excess {calls : List Nat} (endAt : Whole h) (atMost : i ≤ h.length + q.extra)
    (ok : Schedule q h i calls) : i + calls.sum ≤ h.length + q.extra := by
  induction ok with
  | done => exact atMost
  | @poll i k rest short _ _ safe _ ih =>
    have use := safe (h.drop i) (by rw [List.take_append_drop];exact endAt)
    rw [List.length_drop] at use
    rw [List.sum_cons,← Nat.add_assoc]
    exact ih (by omega)

end RCompress.Gzip.Resume.Language.Poll

namespace RCompress.Gzip.Resume.Language.Poll

/-- The reference consults the observed prefix only.
    The terminal length controls the end of the trace. -/
def longest (q : Budget) (h : Bytes) (i : Nat) : List Nat :=
  if i < h.length then
    let n := request q h i
    n :: longest q h (i+n)
  else []
termination_by h.length-i
decreasing_by have : 0 < request q h i := progress ..;omega

theorem safe (q : Budget) {h : Bytes} (complete : Whole h) (i : Nat) :
    Schedule q h i (longest q h i) := by
  rw [longest]
  split
  next earlier =>
    have one := (exact_limit (q := q) complete earlier).mp (Nat.le_refl _)
    exact .poll earlier (progress ..) one.1 one.2 (safe q complete _)
  next done => exact .done (by omega)
termination_by h.length-i
decreasing_by have : 0 < request q h i := progress ..;omega

theorem length_bound {h : Bytes} {q : Budget} {i : Nat} {ks : List Nat}
    (ok : Schedule q h i ks) : ks.length ≤ h.length-i := by
  induction ok with
  | done => exact Nat.zero_le _
  | poll _ _ _ _ _ ih => rw [List.length_cons];omega

end RCompress.Gzip.Resume.Language.Poll

namespace RCompress.Gzip.Resume.Language.Poll

variable {h : Bytes} {q : Budget} {i j : Nat} {ks : List Nat}

theorem dominates (whole : Whole h) (ok : Schedule q h i ks) (ahead : i ≤ j) :
    (longest q h j).length ≤ ks.length := by
  induction ok generalizing j with
  | done h =>
    rw [longest,ite_eq_right (by omega)]
    exact Nat.le_refl _
  | @poll i k rest short _ cap safe _ ih =>
    rw [longest]
    split
    next openAt =>
      have bound := (exact_limit whole short).mpr ⟨cap,safe⟩
      have next := monotone q whole ahead openAt
      rw [List.length_cons,List.length_cons]
      exact Nat.succ_le_succ (ih (by omega))
    next => exact Nat.zero_le _

theorem optimal (q : Budget) (whole : Whole h) :
    Schedule q h 0 (longest q h 0) ∧
    (longest q h 0).sum ≤ h.length+q.extra ∧
    ∀ other, Schedule q h 0 other → (longest q h 0).length ≤ other.length := by
  have cover := safe q whole 0
  have bound := no_excess whole (Nat.zero_le _) cover
  rw [Nat.zero_add] at bound
  exact ⟨cover,bound,fun _ ok => dominates whole ok (Nat.le_refl _)⟩

end RCompress.Gzip.Resume.Language.Poll

namespace RCompress.Gzip.Resume.Language.Poll
open Wire

abbrev Report := List Nat × State × Bytes

/-- Model a source delivering the requested byte count unless it is
    exhausted. Only the reader state and public bounds select the size. -/
def serve (q : Budget) : Nat → State → Bytes → Report
  | 0,s,data => ([],s,data)
  | _+1,.accept x,data => ([],.accept x,data)
  | _+1,.reject,data => ([],.reject,data)
  | _+1,.need w,[] => ([],.need w,[])
  | fuel+1,.need w,x::xs =>
    let k := q.limit (duration w)
    let (gate,extra) := reader.feed (.need w) ((x::xs).take k)
    let (calls,output) := serve q fuel gate (extra ++ (x::xs).drop k)
    (k::calls,output)

theorem complete (q : Budget) (k : Nat) (s : State) (data : Bytes) (enough : data.length ≤ k) :
    (serve q k s data).2 = reader.feed s data := by
  induction k generalizing s data with
  | zero =>
    have empty : data = [] := by simpa using enough
    subst data;rfl
  | succ k ih =>
    cases s with
    | accept x => rw [serve,Scanner.accepted]
    | reject => rw [serve,Scanner.rejected]
    | need w =>
      cases data with
      | nil => rfl
      | cons x xs =>
        let n := q.limit (duration w)
        have pos : 0 < n := progress ..
        have eq := reader.resume (.need w) ((x::xs).take n) ((x::xs).drop n)
        rw [List.take_append_drop] at eq
        rw [serve,eq]
        generalize h : reader.feed (.need w) ((x::xs).take n) = result
        rcases result with ⟨s,extra⟩
        cases s with
        | need t =>
          have done := Scanner.exhausted h
          subst extra
          have small : ((x::xs).drop n).length ≤ k := by rw [List.length_drop];omega
          simpa only [List.nil_append] using ih (.need t) _ small
        | accept => cases k <;> simp [n,serve,Scanner.accepted]
        | reject => cases k <;> simp [n,serve,Scanner.rejected]

end RCompress.Gzip.Resume.Language.Poll

namespace RCompress.Gzip.Resume.Language.Poll
open Wire

theorem first (q : Budget) {n : Nat} {w : Wait} {data : Bytes} (live : data ≠ []) :
    (serve q (n+1) (.need w) data).1 =
      let k := q.limit (duration w)
      let (s,extra) := reader.feed (.need w) (data.take k)
      k :: (serve q n s (extra ++ data.drop k)).1 := by
  cases data with
  | nil => contradiction
  | cons x xs =>
    rw [serve]

theorem last (q : Budget) (n : Nat) (xs : Bytes) :
    (serve q n (.accept ()) xs).1 = [] := by cases n <;> rfl

theorem issued (q : Budget) {h : Bytes} (done : Whole h) (tail : Bytes) {i : Nat}
    {w : Wait} (hit : Reaches (h.take i) (.need w)) (active : i < h.length) (n : Nat)
    (enough : h.length-i ≤ n) :
    (serve q n (.need w) (h.drop i ++ tail)).1 = longest q h i := by
  induction n generalizing i w with
  | zero => omega
  | succ n ih =>
    let k := q.limit (duration w)
    have next : request q h i = k := by rw [request,distance,hit]
    have pos := progress q (duration w)
    have nonempty : h.drop i ++ tail ≠ [] := List.ne_nil_of_length_pos
      (by rw [List.length_append,List.length_drop];omega)
    rw [first q nonempty,longest,ite_eq_left active,next]
    dsimp only
    by_cases reaches : h.length ≤ i+k
    · have endAt : Ends (.need w) (h.drop i) :=
        (hit.right _).mp (by rw [List.take_append_drop];exact done)
      have run := Scanner.accepted_iff.mp endAt
      have fit : (h.drop i).length ≤ k := by rw [List.length_drop];omega
      have eq : reader.feed (.need w) ((h.drop i++tail).take k) =
          (.accept (),tail.take (k-(h.drop i).length)) := by
        rw [List.take_append,List.take_of_length_le fit,Scanner.resume,run]
        exact Scanner.accepted ..
      rw [show q.limit (duration w) = k by rfl,eq]
      simp only [last]
      rw [longest,ite_eq_right (Nat.not_lt_of_ge reaches)]
    · have more := Nat.lt_of_not_ge reaches
      obtain ⟨s,later⟩ := waiting_of_live (before_end done more)
      have found := later
      rw [Reaches,List.take_add,Scanner.resume,hit] at found
      dsimp only [List.nil_append] at found
      have take : (h.drop i++tail).take k = (h.drop i).take k :=
        List.take_append_of_le_length (by rw [List.length_drop];omega)
      have drop : (h.drop i++tail).drop k = h.drop (i+k)++tail := by
        rw [List.drop_append_of_le_length (by rw [List.length_drop];omega),List.drop_drop]
      rw [show q.limit (duration w) = k by rfl,take,drop,found]
      exact congrArg (k::·) (ih later more (by unfold k at *;omega))

def receive (q : Budget) (data : Bytes) := serve q data.length reader.start data

theorem plan (q : Budget) {h : Bytes} (done : Whole h) (tail : Bytes) :
    receive q (h++tail) = (longest q h 0,.accept (),tail) := by
  have len : 0 < h.length := by
    obtain ⟨header,_,eq⟩ := present.mp done
    rw [eq];exact Nat.lt_of_lt_of_le (by decide) (header_min _)
  have beginAt : Reaches (h.take 0) (.need .first) := rfl
  have call := issued q done tail beginAt len (h++tail).length
    (by rw [List.length_append];omega)
  rw [List.drop_zero] at call
  have hit := Scanner.accepted_iff.mp ((initial _).mpr done)
  apply Prod.ext
  · exact call
  · rw [receive,complete _ _ _ _ (Nat.le_refl _),Scanner.resume,hit]
    exact Scanner.accepted ..

end RCompress.Gzip.Resume.Language.Poll

namespace RCompress.Gzip.Resume.Language.Poll

/-- Explore every positive request up to cap and keep the schedules
    satisfying the independent per-boundary safety test. -/
def enumerate (q : Budget) (h : Bytes) (i : Nat) : Nat → List (List Nat)
  | 0 => if h.length ≤ i then [[]] else []
  | n+1 =>
    if h.length ≤ i then [[]] else
      (List.range q.cap).flatMap fun d =>
        if d+1 ≤ distance (h.take i) + q.extra then
          (enumerate q h (i+(d+1)) n).map ((d+1)::·)
        else []

theorem covers {q : Budget} {h : Bytes} (done : Whole h) (i n : Nat) (ks : List Nat) :
    ks ∈ enumerate q h i n ↔ Schedule q h i ks ∧ ks.length ≤ n := by
  induction n generalizing i ks with
  | zero =>
    rw [enumerate]
    split
    next full =>
      constructor
      · intro h;rw [List.mem_singleton.mp h];exact ⟨.done full,Nat.zero_le _⟩
      · intro h;simpa using h.2
    next short =>
      constructor
      · intro h;contradiction
      · rintro ⟨schedule,size⟩
        have nil : ks = [] := by simpa using size
        subst ks
        cases schedule;contradiction
  | succ n ih =>
    rw [enumerate]
    split
    next full =>
      constructor
      · intro h;rw [List.mem_singleton.mp h];exact ⟨.done full,Nat.zero_le _⟩
      · rintro ⟨schedule,_⟩
        cases schedule with
        | done => exact List.mem_cons_self
        | poll => omega
    next openAt =>
      have lt := Nat.lt_of_not_ge openAt
      have active := before_end done lt
      constructor
      · intro mem
        obtain ⟨d,le,rest⟩ := List.mem_flatMap.mp mem
        split at rest
        next affordable =>
          obtain ⟨calls,hit,rfl⟩ := List.mem_map.mp rest
          obtain ⟨ok,length⟩ := (ih _ _).mp hit
          exact ⟨.poll lt (by omega) (List.mem_range.mp le) ((safe_iff active ..).mpr affordable) ok,
            Nat.succ_le_succ length⟩
        next => contradiction
      · rintro ⟨schedule,size⟩
        cases schedule with
        | done => contradiction
        | @poll _ k tail _ pos le safe ok =>
          cases k with
          | zero => contradiction
          | succ d =>
            apply List.mem_flatMap.mpr
            refine ⟨d,List.mem_range.mpr le,?_⟩
            rw [ite_eq_left ((safe_iff active ..).mp safe)]
            exact List.mem_map.mpr ⟨_,(ih ..).mpr ⟨ok,Nat.le_of_succ_le_succ size⟩,rfl⟩

end RCompress.Gzip.Resume.Language.Poll

namespace RCompress.Gzip.Resume.Language.Poll
open Wire

def loop (q : Budget) : Nat → State → Bytes → List Nat → Report
  | 0,s,xs,rev => (rev.reverse,s,xs)
  | _+1,.accept x,xs,rev => (rev.reverse,.accept x,xs)
  | _+1,.reject,xs,rev => (rev.reverse,.reject,xs)
  | _+1,.need w,[],rev => (rev.reverse,.need w,[])
  | n+1,.need w,x::xs,rev =>
    let k := q.limit (duration w)
    let (s,rest) := reader.feed (.need w) ((x::xs).take k)
    loop q n s (rest ++ (x::xs).drop k) (k::rev)

theorem loop_eq (q : Budget) (n : Nat) (s : State) (xs : Bytes) (rev : List Nat) :
    loop q n s xs rev =
      (rev.reverse ++ (serve q n s xs).1, (serve q n s xs).2) := by
  induction n generalizing s xs rev with
  | zero => simp [loop,serve]
  | succ n ih =>
    cases s with
    | accept => simp [loop,serve]
    | reject => simp [loop,serve]
    | need w =>
      cases xs with
      | nil => simp [loop,serve]
      | cons x xs =>
        rw [loop,serve]
        dsimp only
        cases h : reader.feed (.need w) ((x::xs).take (q.limit (duration w))) with
        | mk next rest =>
          simp only [ih,List.reverse_cons,List.append_assoc,List.singleton_append]

def drive (q : Budget) (xs : Bytes) := loop q xs.length reader.start xs []

theorem stepwise (q : Budget) (xs : Bytes) : drive q xs = receive q xs := by
  simp [drive,loop_eq,receive]

end RCompress.Gzip.Resume.Language.Poll

namespace RCompress.Gzip.Resume.Language.Poll

theorem relaxed {cap a b : Nat} (pos : 0 < cap) {h : Bytes} {i : Nat} {ks : List Nat}
    (le : a ≤ b) (ok : Schedule ⟨cap,a,pos⟩ h i ks) : Schedule ⟨cap,b,pos⟩ h i ks := by
  induction ok with
  | done h => exact .done h
  | poll lt k small yes _ ih =>
    exact .poll lt k small (fun xs ok => Nat.le_trans (yes xs ok) (Nat.add_le_add_left le _)) ih

theorem lower_calls {cap a b : Nat} (pos : 0 < cap) {h : Bytes} (ok : Whole h) (le : a ≤ b) :
    (longest ⟨cap,b,pos⟩ h 0).length ≤ (longest ⟨cap,a,pos⟩ h 0).length :=
  dominates ok (relaxed pos le (safe _ ok _)) (Nat.le_refl _)

theorem saturate (q : Budget) (h : Bytes) {i : Nat} (ready : q.cap ≤ q.extra+1) :
    request q h i = q.cap := by
  unfold request Budget.limit;omega

theorem finished (q : Budget) {h : Bytes} (ok : Whole h) (tail : Bytes) :
    let z := drive q (h++tail)
    z.2 = (.accept (),tail) ∧ z.1.sum ≤ h.length+q.extra ∧
    ∀ xs, Schedule q h 0 xs → z.1.length ≤ xs.length := by
  rw [stepwise,plan _ ok]
  exact ⟨rfl,(optimal q ok).2⟩

end RCompress.Gzip.Resume.Language.Poll
