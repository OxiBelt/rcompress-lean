import RCompress.Algorithms.ExchangeEngine

namespace RCompress.Zstd.Huffman.Exchange
open PrefixCode Literals

def slack (n : Nat) := if n < 1024 then 3 else 6

def Summary.spent (s : Summary) :=
  s.jump + (s.lanes.map (fun a => a.bits / 8 + 1)).sum

variable {b : Book} {xs : Bytes}

theorem spent (b : Book) (live : Supported b.alphabet xs) :
    (summarize b xs).spent = (packStreams b (layout xs.length) xs).length := by
  have eq {ys : Bytes} (supported : Supported b.alphabet ys) :
      (observe b ys).bits / 8 + 1 = streamSize b ys := by
    have range (x) (m : x ∈ Training.events ys) : x < b.widths.length := by
      obtain ⟨c,inYs,rfl⟩ := List.mem_map.mp m
      exact width_pos (supported c inYs)
    rw [streamSize,bodyBits,Training.bits,← histogram_price b.widths range];rfl
  by_cases yes : layout xs.length = true
  · obtain ⟨a,c,d,e⟩ := (parts b xs).mp live
    simp only [Summary.spent,summarize,yes,↓reduceIte,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,four_size,eq a,eq c,eq d,eq e]
    omega
  · have no := Bool.eq_false_iff.mpr yes
    simp only [Summary.spent,summarize,no,Bool.false_eq_true,↓reduceIte,List.map_cons,
      List.map_nil,List.sum_cons,List.sum_nil,one_size,eq live,Nat.zero_add,Nat.add_zero]

def totalPrice (b : Book) (o : Summary) (n : Nat) := Trial.baseFee b n + o.spent

theorem accurate (many : Training.varied xs) :
    let b := Training.book xs
    totalPrice b (summarize b xs) xs.length = quote b (Training.emit b).length xs := by
  dsimp only
  have wire : (Training.emit (Training.book xs)).length = headerSize (Training.book xs) :=
    previewTree (Training.complete many)
  rw [totalPrice,Trial.baseFee,spent _ (Training.support xs),quote,wire,Nat.add_assoc]

theorem maxGain (many : Training.varied xs) (t : Trial (Training.book xs)) :
    let b := Training.book xs
    totalPrice b (summarize b xs) xs.length ≤
      t.estimate xs.length (summarize b xs) + slack xs.length := by
  have good := Training.complete many
  let b := Training.book xs
  have upper : headerSize b ≤ headerSize t.altered + 3 :=
    Nat.add_le_add_left (t.ok.limit (Training.cap xs) (Dyadic.mass_limit good).1) 1
  have best : bodyBits b xs ≤ bodyBits t.altered xs :=
    Training.optimal _ (Training.cap xs) (support t.ok (Training.support xs))
  dsimp only
  rw [totalPrice,Trial.baseFee,Trial.estimate,reprice t.ok (Training.support xs),
    spent _ (Training.support xs),slack]
  change fee _ + headerSize b + (packStreams b _ xs).length ≤
    fee _ + (headerSize t.altered + (packStreams t.altered _ xs).length) + _
  split
  next below =>
    have no : layout xs.length = false := decide_eq_false (Nat.not_le_of_lt below)
    rw [no,one_size,one_size];unfold streamSize;omega
  next above =>
    have yes : layout xs.length = true := decide_eq_true (Nat.le_of_not_lt above)
    rw [yes]
    have first := (overhead b xs).2
    have second := (overhead t.altered xs).1
    unfold streamSize at first second
    omega

theorem stays (base : Offer) (ts : List (Trial b)) (o : Summary)
    (expensive : ∀ t ∈ ts, base.size ≤ t.estimate xs.length o) :
    ts.foldl (applyOne xs o) base = base := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨first,tail⟩ := List.forall_mem_cons.mp expensive
    rw [List.foldl_cons,applyOne,ite_eq_right (Nat.not_lt.mpr first)]
    exact ih tail

def initial (b : Book) (n : Nat) (xs : Bytes) (base : Offer) : Offer :=
  if n < base.size then ⟨n,some b,fun _ => fresh b (Training.emit b) (layout xs.length) xs⟩
  else base

def run (old : Option Book) (xs : Bytes) : Offer :=
  let start := carry old xs
  if Training.varied xs then
    let b := Training.book xs
    let o := summarize b xs
    let cost := totalPrice b o xs.length
    let seed := initial b cost xs start
    if cost < seed.size + slack xs.length then
      (Trial.finalists b xs.length seed.size o).foldl (applyOne xs o) seed
    else seed
  else start

theorem initial_eq (old : Option Book) (many : Training.varied xs) :
    let b := Training.book xs
    initial b (totalPrice b (summarize b xs) xs.length) xs (carry old xs) = adaptive old xs := by
  have scored : (freshTree xs).score xs =
      some (totalPrice (Training.book xs) (summarize (Training.book xs) xs) xs.length) :=
    Proposal.scored.mpr ⟨Training.support xs,accurate many⟩
  dsimp only
  simp only [adaptive,many,↓reduceIte,Proposal.improve,scored,initial]
  rfl

theorem run_eq (old : Option Book) (xs : Bytes) : run old xs = improve old xs := by
  rw [run,improve]
  dsimp only
  split
  next many =>
    rw [initial_eq old many]
    split
    · rfl
    next skip =>
      symm
      apply stays
      intro t _
      have h := maxGain many t
      dsimp only at h
      omega
  next uniform => simp [adaptive,uniform]

def guarded : Scheme where
  select := run
  valid old xs cap := by rw [run_eq];exact sound old xs cap

end RCompress.Zstd.Huffman.Exchange
