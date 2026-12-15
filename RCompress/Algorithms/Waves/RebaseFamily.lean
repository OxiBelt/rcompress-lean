import RCompress.Algorithms.Waves.PeriodicOrder

namespace RCompress.LZ.Wave.Rebase

/-- Independent lane choices. The first q hops stay in the same
    original match. Each resulting address must fit the actual cap. -/
def CopyAt (cap d i : Nat) (op : Op) :=
  ∃ q, q*d ≤ i ∧ (q+1)*d ≤ cap ∧ op = .back ((q+1)*d)

def Word (cap : Nat) (t : Token) (xs : List Op) : Prop :=
  match t with
  | .lit b => xs = [.byte b]
  | .copy d n => 0 < d ∧ 0 < n ∧ xs.length = n ∧
      ∀ i op, xs[i]? = some op → CopyAt cap d i op

inductive Program (cap : Nat) : List Token → List Op → Prop where
  | nil : Program cap [] []
  | cons {t ts xs ys} : Word cap t xs → Program cap ts ys → Program cap (t::ts) (xs++ys)

def required : List Token → Nat
  | [] => 0
  | .lit _::ts => required ts
  | .copy d _::ts => max d (required ts)

variable {p : Limits} {h out : Bytes} {t : Token} {ts : List Token} {op : Op}
    {xs ys : List Op} {cap d i : Nat}

theorem Word.length (ok : Word cap t xs) : xs.length = t.size := by
  cases t with
  | lit b =>
    change xs = [.byte b] at ok
    rw [ok];rfl
  | copy => exact ok.2.2.1

theorem Program.length (ok : Program cap ts xs) : xs.length = (Wave.program ts).length := by
  induction ok with
  | nil => rfl
  | cons live _ ih =>
    simp only [List.length_append,live.length,ih,Wave.program,List.flatMap_cons,spell_size]

theorem Word.read (word : Word cap t xs) (valid : Step p h t out) :
    execute h xs = some out := by
  cases t with
  | lit b =>
    rw [show xs = [.byte b] from word,show out = [b] from valid];rfl
  | copy d n =>
    have ⟨_,count,copy⟩ := valid
    apply fromTokens (word.2.2.1.trans count.symm)
    intro j x atJ
    have bound := (List.getElem?_eq_some_iff.mp atJ).choose
    have len := word.2.2.1
    obtain ⟨q,pre,_,rfl⟩ := word.2.2.2 j x atJ
    have pos := copy.1
    have fit := copy.2.1
    have live : j < out.length := by omega
    have got := Shortcut.repeated copy live pre
    rw [next,List.length_append,List.length_take,Nat.min_eq_left (by omega),
      ite_eq_left (by rw [Nat.succ_mul];omega),
      Shortcut.preceding (by rw [Nat.succ_mul];omega)]
    exact got.symm

end RCompress.LZ.Wave.Rebase

namespace RCompress.LZ.Wave.Rebase

variable {p : Limits} {h out : Bytes} {ts : List Token} {xs : List Op} {cap : Nat}

theorem Program.read (ok : Program cap ts xs) (valid : Expands p h ts out) :
    execute h xs = some out := by
  induction ok generalizing h out with
  | nil =>
    obtain rfl := expands_nil.mp valid
    rfl
  | cons word _ ih =>
    obtain ⟨u,v,first,later,rfl⟩ := expands_cons.mp valid
    rw [append,word.read first,Option.bind_eq_bind,Option.bind_some,ih later];rfl

theorem Program.required_le (ok : Program cap ts xs) : required ts ≤ cap := by
  induction ok with
  | nil => exact Nat.zero_le _
  | @cons t ts xs ys word _ ih =>
    cases t with
    | lit => exact ih
    | copy d n =>
      have pos : 0 < xs.length := by rw [word.2.2.1];exact word.2.1
      obtain ⟨q,_,le,_⟩ := word.2.2.2 0 _ (List.getElem?_eq_getElem pos)
      rw [required,Nat.max_le]
      exact ⟨Nat.le_trans (Nat.le_mul_of_pos_left d (Nat.succ_pos _)) le,ih⟩

theorem window (valid : Expands p h ts out) : required ts ≤ p.window := by
  induction valid with
  | nil => exact Nat.zero_le _
  | @cons h t ts a b ok _ ih =>
    cases t with
    | lit => exact ih
    | copy => exact Nat.max_le.mpr ⟨ok.1.1,ih⟩

theorem maximal (valid : Expands p h ts out) (enough : required ts ≤ cap) :
    Program cap ts (Shortcut.program cap ts) := by
  induction valid with
  | nil => exact .nil
  | @cons h t ts a b ok rest ih =>
    cases t with
    | lit => exact .cons rfl (ih enough)
    | copy d n =>
      obtain ⟨le,later⟩ := Nat.max_le.mp enough
      have pos := ok.2.2.1
      have live : Word cap (.copy d n) (Shortcut.copy cap d n) := by
        refine ⟨pos,ok.1.2.1,Shortcut.copySize ..,?_⟩
        intro i x mem
        have lt := (List.getElem?_eq_some_iff.mp mem).choose
        rw [Shortcut.copySize] at lt
        rw [Shortcut.copy,List.getElem?_map,List.getElem?_range lt] at mem
        cases mem
        obtain ⟨inside,_,fit,_⟩ := Shortcut.admissible pos cap i
        rw [Nat.max_eq_left le] at fit
        exact ⟨_,inside,fit,rfl⟩
      exact .cons live (ih later)

theorem exists_iff (valid : Expands p h ts out) :
    (∃ xs, Program cap ts xs) ↔ required ts ≤ cap :=
  ⟨fun ⟨_,h⟩ => h.required_le,fun h => ⟨_,maximal valid h⟩⟩

end RCompress.LZ.Wave.Rebase

namespace RCompress.LZ.Wave.Rebase

def choices (cap d i : Nat) :=
  (List.range (min (cap/d) (i/d+1))).map fun q => Op.back ((q+1)*d)

theorem choices_iff {cap d i : Nat} {x : Op} (pos : 0 < d) :
    x ∈ choices cap d i ↔ CopyAt cap d i x := by
  rw [choices,List.mem_map,CopyAt]
  constructor
  · rintro ⟨q,hit,rfl⟩
    rw [List.mem_range] at hit
    exact ⟨q,(Nat.le_div_iff_mul_le pos).mp (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hit
      (Nat.min_le_right ..))),(Nat.le_div_iff_mul_le pos).mp
      (Nat.lt_of_lt_of_le hit (Nat.min_le_left ..)),rfl⟩
  · rintro ⟨q,a,b,rfl⟩
    rw [← Nat.le_div_iff_mul_le pos] at a b
    exact ⟨q,List.mem_range.mpr (Nat.lt_min.mpr ⟨b,Nat.lt_succ_of_le a⟩),rfl⟩

def demand : List Op → Nat
  | [] => 0
  | .byte _::xs => demand xs
  | .back d::xs => max d (demand xs)

theorem demand_iff {xs : List Op} {k : Nat} :
    demand xs ≤ k ↔ ∀ d, Op.back d ∈ xs → d ≤ k := by
  induction xs with
  | nil => simp [demand]
  | cons x xs ih =>
    cases x with
    | byte => simpa only [demand,List.mem_cons,reduceCtorEq,false_or] using ih
    | back d =>
      rw [demand,Nat.max_le,ih]
      constructor
      · rintro ⟨le,rest⟩ k mem
        rcases List.mem_cons.mp mem with eq|tail
        · cases eq;exact le
        · exact rest _ tail
      · intro all
        exact ⟨all _ List.mem_cons_self,fun k h => all _ (List.mem_cons_of_mem _ h)⟩

theorem Program.bounded {ts : List Token} {xs : List Op} {cap : Nat}
    (ok : Program cap ts xs) : demand xs ≤ cap := by
  rw [demand_iff]
  induction ok with
  | nil => simp
  | @cons t ts left right word _ ih =>
    intro d mem
    rcases List.mem_append.mp mem with h|h
    · cases t with
      | lit b => rw [show left = [.byte b] from word] at h;contradiction
      | copy k n =>
        obtain ⟨i,atI⟩ := List.mem_iff_getElem?.mp h
        obtain ⟨_,_,le,eq⟩ := word.2.2.2 _ _ atI
        cases eq;exact le
    · exact ih d h

end RCompress.LZ.Wave.Rebase
