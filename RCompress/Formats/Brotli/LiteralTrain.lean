import RCompress.Algorithms.DepthSelect

namespace RCompress.Brotli.Write.Train
open Wire PrefixCode

def quick (n : Nat) (xs : List Nat) : Option Entry :=
  if Uniform xs then some ⟨Book.singleton n (xs.headD 0),0⟩
  else
    let hist := histogram n xs
    quote hist (PM.sparse hist 15)

def flat (xs : Bytes) :=
  let stats := Flat.inspect xs
  Entry.mk (Flat.atDepth stats.width) (stats.width*stats.count)

def compareFlat (xs : Bytes) (x : Entry) :=
  let fixed := flat xs
  if fixed.total ≤ x.total then fixed else x

inductive Mode where
  | payload
  | sweep
  | mix
  deriving Repr, Inhabited, DecidableEq, BEq

def plan (mode : Mode) (xs : Bytes) : Entry :=
  match mode with
  | .payload => (quick 256 (symbols xs)).getD (flat xs)
  | .sweep => (fitBooks 256 (symbols xs)).getD (flat xs)
  | .mix => compareFlat xs ((fitBooks 256 (symbols xs)).getD (flat xs))

def prediction (n : Nat) (e : Entry) := (overhead n+e.total+8)/8

def writeBlock (mode : Mode) (xs : Bytes) := packed (plan mode xs).book xs

def adaptive (xs : Bytes) : Bytes :=
  if fits xs then
    let selected := plan .mix xs
    if prediction xs.length selected < storedSize xs.length then packed selected.book xs
    else directStore xs
  else directStore xs

variable {n : Nat} {xs : Bytes} {events : List Nat} {e : Entry} {m : Mode}

theorem pure_ok (room : n ≤ 32768) (src : Source n events) :
    ∃ q, quick n events = some q ∧ Rated n events q ∧ build 15 n events = some q.book := by
  rw [quick,build]
  split
  next same =>
    obtain ⟨ok,zero⟩ := mono src same
    exact ⟨_,rfl,⟨ok,zero.symm⟩,rfl⟩
  next varied =>
    have model := supported src varied (trained_mem room events)
    obtain ⟨q,found,rated,_⟩ := quotation src model
    refine ⟨q,found,rated,?_⟩
    rw [quote,histogram_size] at found
    obtain ⟨_,hit,eq⟩ := Option.bind_eq_some_iff.mp found
    cases eq;exact hit

theorem input (xs : Bytes) : Source 256 (symbols xs) := ⟨by decide,Flat.byte_bound xs⟩

theorem flat_cost (xs : Bytes) : Rated 256 (symbols xs) (flat xs) := by
  rw [flat]
  rw [Flat.width_eq,(Flat.observed xs).1]
  refine ⟨Flat.offered xs,?_⟩
  rw [← cost_eq]
  exact (Flat.size_of (Flat.valid_book (Flat.valid (Flat.byte_bound xs)))).2.2.symm

theorem plans (xs : Bytes) :
    Rated 256 (symbols xs) (plan .payload xs) ∧ Rated 256 (symbols xs) (plan .sweep xs) ∧
    Rated 256 (symbols xs) (plan .mix xs) ∧
    (plan .sweep xs).total ≤ (plan .payload xs).total ∧
    (plan .mix xs).total = min (flat xs).total (plan .sweep xs).total ∧
    build 15 256 (symbols xs) = some (plan .payload xs).book := by
  obtain ⟨q,built,cost,picked⟩ := pure_ok (by decide : 256 ≤ 32768) (input xs)
  obtain ⟨s,win,rated,best,_⟩ := found (by decide : 256 ≤ 32768) (input xs)
  have low := best _ picked
  rw [← cost.correct] at low
  simp only [plan,built,win,Option.getD_some]
  refine ⟨cost,rated,?_,low,?_,picked⟩
  · simp only [compareFlat]
    split <;> first | exact flat_cost xs | exact rated
  · simp only [compareFlat]
    split <;> omega

theorem rated (mode : Mode) (xs : Bytes) : Rated 256 (symbols xs) (plan mode xs) := by
  obtain ⟨a,b,c,_⟩ := plans xs
  cases mode <;> assumption

theorem byte_count (ok : Rated 256 (symbols xs) e) :
    (packed e.book xs).length = prediction xs.length e := by
  rw [packed_eq ok.1,wire_size,prediction,ok.correct,bill_eq]

theorem size (mode : Mode) (xs : Bytes) : (writeBlock mode xs).length = prediction xs.length (plan mode xs) :=
  byte_count (rated mode xs)

theorem compressed (mode : Mode) (ctx : ContextTables) (src : Sources) (room : fits xs) :
    Stream ctx src false (writeBlock mode xs) xs := by
  have ok := (rated mode xs).1
  rw [writeBlock,packed_eq ok]
  exact stream room ok _ _

theorem adaptive_ok (ctx : ContextTables) (src : Sources) (xs : Bytes) :
    Stream ctx src false (adaptive xs) xs ∧ (adaptive xs).length ≤ storedSize xs.length ∧
      (fits xs → (adaptive xs).length = min (storedSize xs.length)
        (min (Flat.run xs).length (writeBlock .sweep xs).length)) := by
  obtain ⟨_,sweep,mixed,_,choice,_⟩ := plans xs
  have a := byte_count (flat_cost xs)
  have b : (Flat.run xs).length = prediction xs.length (flat xs) := a
  have c := size .sweep xs
  have d := size .mix xs
  have smaller : (writeBlock .mix xs).length = min (Flat.run xs).length (writeBlock .sweep xs).length := by
    rw [b,c,d,prediction,prediction,prediction,choice];omega
  have stored : Stream ctx src false (directStore xs) xs := by rw [directStore_eq];apply store_spec
  simp only [adaptive]
  split
  next room =>
    split
    next win =>
      exact ⟨compressed .mix _ _ room,show (writeBlock .mix xs).length ≤ _ by omega,
        fun _ => show (writeBlock .mix xs).length = _ by omega⟩
    next loss =>
      exact ⟨stored,Nat.le_of_eq (direct_size xs),fun _ => by rw [direct_size];omega⟩
  next invalid =>
    exact ⟨stored,Nat.le_of_eq (direct_size xs),fun assumed => False.elim (invalid assumed)⟩

theorem decoded (s : Standard) (budget : xs.length ≤ n) : decompress s n (adaptive xs) = some xs :=
  decode_iff.mpr ⟨budget,(adaptive_ok _ _ _).1⟩

end RCompress.Brotli.Write.Train
