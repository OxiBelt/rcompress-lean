import RCompress.Prefix.Histogram
import RCompress.Formats.Deflate.DynamicEncode

namespace RCompress.Deflate.Training
open LZ Wire PrefixCode RCompress.Deflate.Dynamic

def symbol : Token → Nat
  | .lit b => b.toNat
  | .copy _ n => lengthSymbol n

def offset : Token → Option Nat
  | .lit _ => none
  | .copy d _ => some (Band.find d offsets)

def left (ts : List Token) := (ts.map symbol) ++ [256]
def right (ts : List Token) := ts.filterMap offset

def extra : Token → Nat
  | .lit _ => 0
  | .copy d n => (Band.selected lengths n).width + (Band.selected offsets d).width

def extras (ts : List Token) := (ts.map extra).sum

variable {h xs : Bytes} {ts : List Token} {t : Token}

theorem left_range (ok : Expands limits h ts xs) : ∀ s ∈ left ts, s < 286 := by
  induction ok with
  | nil => simp [left]
  | @cons h t ts a b step _ ih =>
    rw [show left (t::ts) = symbol t :: left ts by simp [left],List.forall_mem_cons]
    refine ⟨?_,ih⟩
    cases t with
    | lit b => have := b.toNat_lt;change b.toNat < 286;omega
    | copy d n =>
      have le := (length_range step.1.2.2.1 step.1.2.2.2).2
      exact Nat.lt_succ_of_le le

theorem right_range (ok : Expands limits h ts xs) : ∀ s ∈ right ts, s < 30 := by
  induction ok with
  | nil => simp [right]
  | @cons h t ts a b step _ ih =>
    cases t with
    | lit => exact ih
    | copy d n =>
      exact List.forall_mem_cons.mpr ⟨distance_range step.2.2.1 step.1.1,ih⟩

theorem end_used (ts : List Token) : 256 ∈ left ts := by simp [left]

theorem active (b : Books) (ok : Ready b.ll b.dd ts) :
    (∀ s ∈ left ts, 0 < width b.literals s) ∧ (∀ s ∈ right ts, 0 < width b.distances s) := by
  constructor
  · intro s mem
    rcases List.mem_append.mp mem with hit | last
    · obtain ⟨t,h,rfl⟩ := List.mem_map.mp hit
      have item := ok.2 t h
      cases t with
      | lit => exact item
      | copy => exact item.2.2.2.2.1
    · rw [List.mem_singleton.mp last];exact ok.1
  · intro s mem
    obtain ⟨t,h,eq⟩ := List.mem_filterMap.mp mem
    have item := ok.2 t h
    cases t with
    | lit => contradiction
    | copy d n =>
      have same : Band.find d offsets = s := Option.some.inj eq
      rw [← same]
      exact item.2.2.2.2.2

theorem ready (b : Books) (path : Expands limits h ts xs)
    (lit : ∀ s ∈ left ts, 0 < width b.literals s)
    (dist : ∀ s ∈ right ts, 0 < width b.distances s) : Ready b.ll b.dd ts := by
  refine ⟨lit 256 (end_used ts),?_⟩
  intro t mem
  have range := (dense_ready path).2 t mem
  have one := lit (symbol t) (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨t,mem,rfl⟩)))
  cases t with
  | lit => exact one
  | copy d n =>
    exact ⟨range.1,range.2.1,range.2.2.1,range.2.2.2.1,one,
      dist _ (List.mem_filterMap.mpr ⟨_,mem,rfl⟩)⟩

theorem body_price (b : Books) (ts : List Token) :
    (body b.ll b.dd ts).length = PrefixCode.bill b.literals (left ts) +
      PrefixCode.bill b.distances (right ts) + extras ts := by
  have ll (s : Nat) : (b.ll.word s).length = width b.literals s := book_size ..
  have dd (s : Nat) : (b.dd.word s).length = width b.distances s := book_size ..
  induction ts with
  | nil => simp [body,emit,ll,left,PrefixCode.bill,right,extras]
  | cons t ts ih =>
    rw [body,List.length_append,ih]
    cases t <;>
      simp only [emit,List.length_append,ll,dd,Band.tailBits,low_length,PrefixCode.bill,left,
        right,extras,List.map_cons,List.sum_cons,List.cons_append,List.filterMap_cons,
        symbol,offset,extra] <;> omega

end RCompress.Deflate.Training
