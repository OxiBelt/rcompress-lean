import RCompress.Algorithms.DepthBank

namespace RCompress.Brotli.Write.Train
open PrefixCode

structure Entry where
  book : Book
  data : Nat

def Entry.total (e : Entry) := e.book.bits.length + e.data
def Rated (n : Nat) (events : List Nat) (e : Entry) :=
  e.book.Sends n events ∧ e.data = cost e.book events

def Match (n : Nat) (events ws : List Nat) (rival : Book) :=
  ∃ c, (prefixCode n).accepts c rival.bits ∧ Run.Aux.Has c ws ∧
    ∀ i ∈ events, rival.Agrees c i

def floor (n : Nat) := min (4+alphabetBits n) 12

def quote (hist ws : List Nat) : Option Entry := do
  let book ← assign hist.length ws
  return ⟨book,PM.pathCost hist ws⟩

variable {n : Nat} {xs ws : List Nat} {e g : Entry} {b : Book}

theorem Rated.correct (ok : Rated n xs e) : e.total = price e.book xs :=
  congrArg (e.book.bits.length + ·) ok.2

theorem minimum_data (src : Source n xs) (other : Match n xs ws b) :
    floor n + PM.pathCost (histogram n xs) ws ≤ price b xs := by
  obtain ⟨c,accepted,words,allowed⟩ := other
  have bound := (facts accepted).1
  have cost : cost b xs = bill ws xs := by
    rw [cost,bill]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i h
    rw [(allowed i h).2,(words i).2 (allowed i h).1]
  rw [price,cost,histogram_price _ src.2]
  exact Nat.add_le_add_right bound _

theorem quotation (src : Source n xs) (model : Model n xs ws) :
    ∃ x, quote (histogram n xs) ws = some x ∧ Rated n xs x ∧
      ∀ b, Match n xs ws b → x.total ≤ price b xs := by
  obtain ⟨size,fit,full,cover⟩ := model
  obtain ⟨issued,hit,sends,billEq,best,_⟩ := book_ok (Nat.le_of_eq size) fit full cover
  refine ⟨⟨issued,bill ws xs⟩,?_,⟨sends,billEq.symm⟩,?_⟩
  · simp [quote,histogram_size,hit,histogram_price _ src.2]
  · rintro b ⟨c,read,same,ok⟩
    have eq : cost b xs = bill ws xs := by
      rw [cost,bill]
      apply congrArg List.sum
      apply List.map_congr_left
      intro i h
      rw [(ok i h).2,(same i).2 (ok i h).1]
    rw [price,eq]
    exact Nat.add_le_add_right (best.2 _ _ read same) _

def reject (hist : List Nat) (e : Entry) (ws : List Nat) :=
  decide (e.total ≤ floor hist.length + PM.pathCost hist ws)

def update (hist : List Nat) (e : Entry) (ws : List Nat) :=
  if reject hist e ws then e
  else match quote hist ws with
    | some x => if x.total < e.total then x else e
    | none => e

theorem gate (src : Source n xs) (inc : Rated n xs e) (model : Model n xs ws) :
    let next := update (histogram n xs) e ws
    Rated n xs next ∧ next.total ≤ e.total ∧ ∀ b, Match n xs ws b → next.total ≤ price b xs := by
  obtain ⟨x,hit,valid,best⟩ := quotation src model
  rw [update]
  split
  next closed =>
    rw [reject,histogram_size,decide_eq_true_eq] at closed
    exact ⟨inc,Nat.le_refl _,fun _ r => Nat.le_trans closed (minimum_data src r)⟩
  next =>
    rw [hit]
    dsimp only
    split
    next win => exact ⟨valid,Nat.le_of_lt win,best⟩
    next skip => exact ⟨inc,Nat.le_refl _,fun _ r => Nat.le_trans (Nat.le_of_not_lt skip) (best _ r)⟩

end RCompress.Brotli.Write.Train
