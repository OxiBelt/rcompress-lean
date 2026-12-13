import RCompress.Oracle.TotalHeader

namespace RCompress.Brotli.Write.Train.Oracle
open PrefixCode

structure Stored where
  widths : List Nat
  book : Book

def precompute (n : Nat) :=
  (layouts n n 32768).filterMap fun ws =>
    (assign n ws).map (Stored.mk ws)

def scores (pool : List Stored) (hist events : List Nat) :=
  pool.filterMap fun item =>
    if accepted events item.widths then
      some (Entry.mk item.book (PM.pathCost hist item.widths))
    else none

def lookup (pool : List Stored) (n : Nat) (events : List Nat) :=
  if Uniform events then some (Entry.mk (.singleton n (events.headD 0)) 0)
  else (scores pool (histogram n events) events).minOn? Entry.total

variable {n : Nat} {events : List Nat} {x : Entry}

theorem scores_iff :
    x ∈ scores (precompute n) (histogram n events) events ↔
      ∃ ws ∈ feasibleRows n events, quote (histogram n events) ws = some x := by
  constructor
  · intro hit
    obtain ⟨stored,held,priced⟩ := List.mem_filterMap.mp hit
    obtain ⟨ws,seen,built⟩ := List.mem_filterMap.mp held
    obtain ⟨book,emitted,rfl⟩ := Option.map_eq_some_iff.mp built
    split at priced
    next yes =>
      cases priced
      exact ⟨_,List.mem_filter.mpr ⟨seen,yes⟩,by simp [quote,histogram_size,emitted]⟩
    next => contradiction
  · rintro ⟨ws,member,hit⟩
    obtain ⟨seen,ok⟩ := List.mem_filter.mp member
    rw [quote,histogram_size] at hit
    obtain ⟨b,stored,price⟩ := Option.bind_eq_some_iff.mp hit
    cases price
    exact List.mem_filterMap.mpr ⟨⟨ws,b⟩,List.mem_filterMap.mpr ⟨_,seen,by simp [stored]⟩,
      by simp [ok]⟩

theorem cached (small : n ≤ 256) (src : Source n events) :
    ∃ x, lookup (precompute n) n events = some x ∧ Global n events x := by
  by_cases one : Uniform events
  · have old := global small src
    rw [show lookup (precompute n) n events = exact n events by simp [lookup,exact,one]]
    exact old
  have legal := fun ws (hit : ws ∈ feasibleRows n events) => exhaustive.mp hit
  have start := supported src one (trained_mem (by omega : n ≤ 32768) events)
  obtain ⟨first,hit,_⟩ := quotation src start
  have member := scores_iff.mpr ⟨_,exhaustive.mpr start,hit⟩
  let list := scores (precompute n) (histogram n events) events
  let winner := list.minOn Entry.total (List.ne_nil_of_mem member)
  have inside : winner ∈ list := List.minOn_mem
  obtain ⟨row,seen,rate⟩ := scores_iff.mp inside
  obtain ⟨result,good,correct,_⟩ := quotation src (legal _ seen)
  have eq : result = winner := Option.some.inj (good.symm.trans rate)
  refine ⟨winner,?_,eq ▸ correct,?_⟩
  · rw [lookup,ite_eq_right one]
    exact List.minOn?_eq_some_minOn (List.ne_nil_of_mem member)
  · intro b rival
    obtain ⟨ws,valid,spelling⟩ := represents one rival
    obtain ⟨item,priced,_,best⟩ := quotation src (legal _ valid)
    have m : item ∈ list := scores_iff.mpr ⟨ws,valid,priced⟩
    exact Nat.le_trans (List.apply_minOn_le_of_mem m) (best _ spelling)

theorem agree {y : Entry} (a : Global n events x) (b : Global n events y) :
    x.total = y.total := by
  have lo := a.2 _ b.1.1
  have hi := b.2 _ a.1.1
  rw [← a.1.correct] at hi
  rw [← b.1.correct] at lo
  exact Nat.le_antisymm lo hi

end RCompress.Brotli.Write.Train.Oracle
