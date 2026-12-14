import RCompress.Cost.FloorMeter

namespace RCompress.Deflate.Dynamic.Floor
open Wire PrefixCode

def support (xs : List Nat) := xs.countP (fun i => 0 < i)

structure Bill (p : Prices) (prev : Option Nat) (xs : List Nat) (bits : Nat)
    (s : Totals) : Prop where
  price : s.bill p ≤ bits
  live : s.live p
  capacity : 2*xs.length ≤ 5*bits+236*s.longs
  active : support xs ≤ s.direct+6*s.repeats
  entry : prev.getD 0 = 0 → 0 < support xs → 0 < s.direct
  exit : 0 < prev.getD 0 → 0 ∈ xs → 0 < s.zeros+s.longs
  barrier : ∀ i j, i < j → 0 < width xs i → xs[j]? = some 0 → s.zeros = 0 →
    2*(i+1)+236 ≤ 5*bits+236*s.longs

variable {p : Prices} {prev : Option Nat} {xs : List Nat} {w n a b : Nat} {s t : Totals}

theorem barrier (f : First p prev w n a s) (g : Bill p (some w) xs b t) (i j : Nat)
    (lt : i < j) (atI : 0 < width (List.replicate n w ++ xs) i)
    (atJ : (List.replicate n w ++ xs)[j]? = some 0) (z : (s.plus t).zeros = 0) :
    2*(i+1)+236 ≤ 5*(a+b)+236*(s.plus t).longs := by
  simp only [Totals.plus] at z ⊢
  rw [width] at atI
  have len : (List.replicate n w).length = n := List.length_replicate
  have cap := f.capacity
  by_cases low : i < n
  · rw [List.getElem?_append_left (by omega),List.getElem?_replicate,ite_eq_left low,
      Option.getD_some] at atI
    by_cases both : j < n
    · rw [List.getElem?_append_left (by omega),List.getElem?_replicate,ite_eq_left both,
        Option.some.injEq] at atJ
      omega
    rw [List.getElem?_append_right (by omega)] at atJ
    have e := g.exit atI (List.mem_of_getElem? atJ);omega
  · rw [List.getElem?_append_right (by omega),len] at atI atJ
    have e := g.barrier (i-n) (j-n) (by omega) atI atJ (by omega)
    omega

theorem step (f : First p prev w n a s) (g : Bill p (some w) xs b t) :
    Bill p prev (List.replicate n w++xs) (a+b) (s.plus t) := by
  constructor
  · have eq : (s.plus t).bill p = s.bill p + t.bill p := by
      simp only [Totals.plus,Totals.bill,Nat.add_mul];omega
    rw [eq];exact Nat.add_le_add f.price g.price
  · have left := f.live
    have right := g.live
    simp only [Totals.live,Totals.plus] at left right ⊢;omega
  · have := f.capacity
    have := g.capacity
    rw [List.length_append,List.length_replicate];simp only [Totals.plus];omega
  · have pos := f.active
    have more := g.active
    simp only [support,List.countP_append,List.countP_replicate,decide_eq_true_eq,
      Totals.plus] at more ⊢
    split <;> omega
  · intro old
    have head := f.entry old
    have tail := g.entry
    simp only [support,List.countP_append,List.countP_replicate,decide_eq_true_eq,
      Option.getD_some,Totals.plus] at tail ⊢
    split <;> omega
  · intro old mem
    simp only [List.mem_append,List.mem_replicate] at mem
    have left := f.exit old
    have right := g.exit
    simp only [Option.getD_some,Totals.plus] at right ⊢
    by_cases nw : w = 0
    · have := left nw;omega
    · have := right (by omega) (mem.resolve_left (by omega));omega
  · exact barrier f g

theorem recorded {m : Metadata} {bs : Bits} (path : Widths m.alphabet prev xs bs) :
    ∃ s, Bill (prices m) prev xs bs.length s := by
  induction path with
  | done =>
    refine ⟨{},?_⟩
    constructor <;> simp [Totals.bill,Totals.live,support,width]
  | step run _ ih =>
    obtain ⟨s,f⟩ := first (m := m) run
    obtain ⟨t,g⟩ := ih
    rw [List.length_append]
    exact ⟨_,step f g⟩

end RCompress.Deflate.Dynamic.Floor
