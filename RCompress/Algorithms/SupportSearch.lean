import RCompress.Cost.Retained
import RCompress.Formats.Brotli.LiteralTrain

namespace RCompress.Brotli.Write.Train.Extension
open PrefixCode

def search (budget n : Nat) (xs : List Nat) :=
  if Uniform xs then some (Entry.mk (.singleton n (xs.headD 0)) 0)
  else
    let hist := histogram n xs
    solve hist (rows hist budget)

variable {events : List Nat} {n budget i j : Nat} {x y : Entry} {xs : Bytes}

theorem exact (room : n ≤ 32768) (src : Source n events) (budget : Nat) :
    ∃ x, search budget n events = some x ∧ Rated n events x ∧
      (Uniform events ≠ true → SearchOK n events (rows (histogram n events) budget) x) ∧
      ∀ y, fitBooks n events = some y → x.total ≤ y.total := by
  by_cases same : Uniform events
  · obtain ⟨e,found,ok,_⟩ := found room src
    have eq : search budget n events = fitBooks n events := by simp [search,fitBooks,same]
    exact ⟨e,eq.trans found,ok,fun bad => False.elim (bad same),fun y hit =>
      by rw [found] at hit;cases hit;exact Nat.le_refl _⟩
  · have valid := fun ws h => all src same (budget := budget) (ws := ws) h
    have inclusion := sub (histogram n events) budget
    have hit := inclusion (trained_mem room events)
    obtain ⟨x,result,best⟩ := complete src valid (List.ne_nil_of_mem hit)
    refine ⟨x,by rw [search,ite_eq_right same];exact result,best.1,fun _ => best,?_⟩
    intro y baseline
    rw [fitBooks,ite_eq_right same] at baseline
    exact improves src inclusion valid baseline result

theorem wider (src : Source n events) (le : i ≤ j)
    (first : search i n events = some x) (second : search j n events = some y) :
    y.total ≤ x.total := by
  by_cases same : Uniform events
  · rw [search,ite_eq_left same] at first second
    cases first;cases second;exact Nat.le_refl _
  · rw [search,ite_eq_right same] at first second
    exact improves src (nested _ le) (fun _ => all src same) first second

theorem every (src : Source 256 events) (many : Uniform events ≠ true)
    (hit : search 21 256 events = some x) (gap depth : Nat)
    (legal : depth ∈ depths (PM.Gaps.mask gap (histogram 256 events))) (b : Book)
    (rival : Match 256 events
      (PM.forced (PM.Gaps.mask gap (histogram 256 events)) (histogram 256 events) depth) b) :
    x.total ≤ price b events := by
  obtain ⟨entry,found,_,best,_⟩ := exact (by decide : 256 ≤ 32768) src 21
  rw [hit] at found;cases found
  exact (best many).2 _ (includes (by simp) _ _ legal) b rival

def result (budget : Nat) (xs : Bytes) :=
  (search budget 256 (symbols xs)).getD (flat xs)

def select (budget : Nat) (xs : Bytes) := compareFlat xs (result budget xs)

def encode (budget : Nat) (xs : Bytes) : Bytes :=
  if fits xs then
    let x := select budget xs
    if prediction xs.length x < storedSize xs.length then packed x.book xs
    else directStore xs
  else directStore xs

theorem selected (budget : Nat) (xs : Bytes) :
    Rated 256 (symbols xs) (select budget xs) ∧ (select budget xs).total ≤ (plan .mix xs).total := by
  obtain ⟨new,yes,ok,_,cost⟩ := exact (by decide : 256 ≤ 32768) (input xs) budget
  obtain ⟨old,built,_⟩ := found (by decide : 256 ≤ 32768) (input xs)
  have low := cost _ built
  simp only [select,result,plan,compareFlat,built,yes,Option.getD_some]
  have base := flat_cost xs
  split <;> split <;> constructor <;> first | assumption | omega

theorem contract (ctx : ContextTables) (src : Sources) (budget : Nat) (xs : Bytes) :
    Stream ctx src false (encode budget xs) xs ∧ (encode budget xs).length ≤ (adaptive xs).length := by
  obtain ⟨good,cheap⟩ := selected budget xs
  have raw : Stream ctx src false (directStore xs) xs := by rw [directStore_eq];apply store_spec
  have same := byte_count good
  have prior := byte_count (rated .mix xs)
  have le : prediction xs.length (select budget xs) ≤ prediction xs.length (plan .mix xs) := by
    unfold prediction;omega
  simp only [encode,adaptive]
  split
  next room =>
    split
    next win =>
      refine ⟨by rw [packed_eq good.1];exact stream room good.1 _ _,?_⟩
      split <;> rw [same] <;> first | rwa [prior] | rw [direct_size];omega
    next loss =>
      refine ⟨raw,?_⟩
      rw [ite_eq_right (by omega : ¬prediction xs.length (plan .mix xs) < storedSize xs.length)]
      exact Nat.le_refl _
  next => exact ⟨raw,Nat.le_refl _⟩

theorem roundtrip (s : Standard) (budget : Nat) (ok : xs.length ≤ n) :
    decompress s n (encode budget xs) = some xs :=
  decode_iff.mpr ⟨ok,(contract _ _ _ _).1⟩

end RCompress.Brotli.Write.Train.Extension
