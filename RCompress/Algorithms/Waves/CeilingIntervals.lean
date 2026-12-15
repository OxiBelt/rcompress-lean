import RCompress.Algorithms.Waves.CeilingClasses
import RCompress.Algorithms.Waves.BudgetSearch

namespace RCompress.LZ.Wave.Rebase.Bounds
open Shortcut

def signature (w c : Nat) (ts : List Token) := (Shortcut.program c ts).map (clip w)

/-- An intersection of half-open intervals, with upper sentinel stop. -/
def band (w c stop : Nat) : List Token → Nat × Nat
  | [] => (0,stop)
  | .lit _ :: ts => band w c stop ts
  | .copy d n :: ts =>
    let b := band w c stop ts
    (max (anchor w n d c) b.1,min (nextChange w n d c stop) b.2)

variable {ts : List Token} {p : Limits} {h out : Bytes} {w c y stop : Nat}

theorem safe (valid : Expands p h ts out) (room : required ts ≤ c) (lt : c < stop) :
    let b := band w c stop ts
    required ts ≤ b.1 ∧ b.1 ≤ c ∧ c < b.2 ∧ b.2 ≤ stop := by
  induction valid with
  | nil => exact ⟨Nat.le_refl _,Nat.zero_le _,lt,Nat.le_refl _⟩
  | @cons hist t ts a b first rest ih =>
    cases t with
    | lit => exact ih room
    | copy d n =>
      have ⟨one,more⟩ := Nat.max_le.mp room
      have localBand := contained (n := n) (w := w) first.2.2.1 one lt
      have tailBand := ih more
      simp only [band,required]
      dsimp only at tailBand
      omega

theorem split {xs ys a b : List Op} (eq : xs.length = ys.length) :
    xs++a = ys++b ↔ xs = ys ∧ a = b :=
  ⟨fun h => List.append_inj h eq,by rintro ⟨rfl,rfl⟩;rfl⟩

theorem exact (valid : Expands p h ts out) (room : required ts ≤ c)
    (other : required ts ≤ y) (lt : y < stop) :
    signature w c ts = signature w y ts ↔
      (band w c stop ts).1 ≤ y ∧ y < (band w c stop ts).2 := by
  induction valid with
  | nil => exact iff_of_true rfl ⟨Nat.zero_le _,lt⟩
  | @cons hist t ts a b first rest ih =>
    have left : signature w c (t::ts) =
        (Shortcut.spell c t).map (clip w) ++ signature w c ts := List.map_append
    have right : signature w y (t::ts) =
        (Shortcut.spell y t).map (clip w) ++ signature w y ts := List.map_append
    rw [left,right,split (by rw [List.length_map,List.length_map,Shortcut.count,Shortcut.count])]
    cases t with
    | lit =>
      rw [band,ih room other]
      exact and_iff_right rfl
    | copy d n =>
      have ⟨c1,c2⟩ := Nat.max_le.mp room
      have ⟨y1,y2⟩ := Nat.max_le.mp other
      change view w n d c = view w n d y ∧ _ ↔ _
      rw [interval first.2.2.1 c1 y1 lt,ih c2 y2,band]
      dsimp only;omega

theorem key (valid : Expands p h ts out) (room : required ts ≤ c) (lt : c < stop) :
    signature w c ts = signature w (band w c stop ts).1 ts := by
  have ⟨a,b,k,_⟩ := safe (w := w) valid room lt
  exact (exact valid room a (Nat.lt_of_le_of_lt b lt)).mpr
    ⟨Nat.le_refl _,Nat.lt_of_le_of_lt b k⟩

end RCompress.LZ.Wave.Rebase.Bounds

namespace RCompress.LZ.Wave.Rebase.Bounds
open Shortcut

variable {d n w c y stop : Nat} {xs : List Op} {ts : List Token}
    {p : Limits} {h out : Bytes}

theorem word_min (ok : Word y (.copy d n) xs)
    (same : view w n d c = xs.map (clip w)) : anchor w n d c ≤ y := by
  have pos := ok.1
  have size := ok.2.2.1
  have enough : d ≤ y := by
    obtain ⟨q,_,le,_⟩ := ok.2.2.2 0 _ (List.getElem?_eq_getElem (by rw [size];exact ok.2.1))
    exact Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) le
  rw [anchor,Nat.max_le]
  refine ⟨enough,?_⟩
  apply Nat.le_of_not_gt
  intro h
  have short : ceiling y d < min w n := by
    rw [← Nat.not_le,fit pos]
    exact Nat.not_le_of_lt (Nat.lt_of_lt_of_le h (Nat.min_le_left ..))
  rw [previous pos enough] at short
  let i := y/d*d
  have lt : i < n := Nat.lt_of_lt_of_le short (Nat.min_le_right ..)
  have width : i < w := Nat.lt_of_lt_of_le short (Nat.min_le_left ..)
  have got := List.getElem?_eq_getElem (l := xs) (i := i) (by rw [size];exact lt)
  obtain ⟨q,_,le,eqx⟩ := ok.2.2.2 i _ got
  rw [eqx] at got
  have small : (q+1)*d ≤ i := Nat.mul_le_mul_right d ((Nat.le_div_iff_mul_le pos).mpr le)
  have eq := congrArg (fun zs : List Op => zs[i]?) same
  rw [lane lt,List.getElem?_map,got] at eq
  have matchAt : min w (offset c d i) = min w ((q+1)*d) := Op.back.inj (Option.some.inj eq)
  rw [whole] at matchAt
  have first : i < ceiling c d :=
    Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) (Nat.lt_of_lt_of_le h (Nat.le_trans
      (Nat.min_le_right ..) (Nat.le_max_right ..)))
  have later := (direct_bound pos i).1
  omega

theorem minimal (ok : Program y ts xs)
    (same : signature w c ts = xs.map (clip w)) (stop : Nat) : (band w c stop ts).1 ≤ y := by
  induction ok with
  | nil => exact Nat.zero_le _
  | @cons t ts a b one more ih =>
    have left : signature w c (t::ts) =
        (Shortcut.spell c t).map (clip w) ++ signature w c ts := List.map_append
    rw [left,List.map_append] at same
    have ⟨eq,rest⟩ := List.append_inj same
      (by rw [List.length_map,List.length_map,one.length,Shortcut.count])
    cases t with
    | lit => exact ih rest
    | copy => exact Nat.max_le.mpr ⟨word_min one eq,ih rest⟩

theorem adjust (ok : Program c ts xs) (space : demand xs ≤ y) : Program y ts xs := by
  rw [demand_iff] at space
  induction ok with
  | nil => exact .nil
  | @cons t ts a b word more ih =>
    refine .cons ?_ (ih fun d h => space d (List.mem_append_right _ h))
    cases t with
    | lit => exact word
    | copy d n =>
      refine ⟨word.1,word.2.1,word.2.2.1,?_⟩
      intro i op hit
      obtain ⟨k,le,_,rfl⟩ := word.2.2.2 _ _ hit
      exact ⟨k,le,space _ (List.mem_append_left _ (List.mem_iff_getElem?.mpr ⟨i,hit⟩)),rfl⟩

theorem least_iff (valid : Expands p h ts out) (room : required ts ≤ c) (lt : c < stop) :
    (∃ xs, Program y ts xs ∧ signature w c ts = xs.map (clip w)) ↔
    (band w c stop ts).1 ≤ y := by
  constructor
  · rintro ⟨xs,ok,same⟩
    exact minimal ok same _
  · intro le
    have ⟨lower,_,_,_⟩ := safe (w := w) valid room lt
    have possible := maximal valid lower
    exact ⟨_,adjust possible (Nat.le_trans possible.bounded le),key valid room lt⟩

end RCompress.LZ.Wave.Rebase.Bounds

namespace RCompress.LZ.Wave.Rebase.Bounds
open Shortcut

variable {p : Limits} {h out : Bytes} {ts : List Token} {w c y stop : Nat}
    {menu : List Mode} {f : Fee} {budget : Nat}

theorem tight (valid : Expands p h ts out) (room : required ts ≤ c) (lt : c < stop) :
    let k := (band w c stop ts).1
    demand (Shortcut.program k ts) = k := by
  have ⟨lower,_,_,_⟩ := safe (w := w) valid room lt
  have live := maximal valid lower
  exact Nat.le_antisymm live.bounded
    (minimal (adjust live (Nat.le_refl _)) (key valid room lt) stop)

theorem limit (w c stop : Nat) (ts : List Token) :
    (band w c stop ts).1 ≤ max (required ts) (2*w-2) := by
  induction ts with
  | nil => exact Nat.zero_le _
  | cons t ts ih =>
    cases t with
    | lit => exact ih
    | copy d n =>
      have := sufficient w n d
      simp only [band,required,anchor];omega

theorem enough (valid : Expands p h ts out) (room : required ts ≤ c)
    (high : max (required ts) (2*w-2) ≤ y) (le : y ≤ c) :
    signature w c ts = signature w y ts := by
  have ⟨_,_,lt,_⟩ := safe (w := w) valid room (Nat.lt_succ_self c)
  exact (exact valid room (by omega) (Nat.lt_succ_of_le le)).mpr
    ⟨Nat.le_trans (limit ..) high,by omega⟩

theorem preserve (valid : Expands p h ts out) (room : required ts ≤ c)
    (other : required ts ≤ y) (same : signature w c ts = signature w y ts)
    (width : ∀ m ∈ menu, m.width ≤ w) :
    Within ts menu f budget c ↔ Within ts menu f budget y := by
  constructor
  · rintro ⟨xs,ok,tasks,live,price⟩
    exact ⟨_,maximal valid other,tasks,(schedules same width).mp (ok.keeps live),price⟩
  · rintro ⟨xs,ok,tasks,live,price⟩
    exact ⟨_,maximal valid room,tasks,(schedules same width).mpr (ok.keeps live),price⟩

end RCompress.LZ.Wave.Rebase.Bounds
