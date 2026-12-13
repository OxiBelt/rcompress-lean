import RCompress.Cost.PiecePrice

namespace RCompress.Brotli.Run
open PrefixCode
open Deflate.Describe.Joint (Tariff fees plus plus_some)

def posted (d : Nat) := if d = 0 then none else some d
def regular (ds : List Nat) : Prices := fun s => posted (width (placeLengths ds) s)

structure Grid where
  copy : Nat
  zero : Nat
  deriving Inhabited, Repr, DecidableEq, BEq

def gridOf (ds : List Nat) := Grid.mk (width (placeLengths ds) 16) (width (placeLengths ds) 17)

def Grid.model (g : Grid) (w d : Nat) : Prices := fun s =>
  posted (if s = w then d else if s = 16 then g.copy else g.zero)

def Grid.lock (g : Grid) (w d : Nat) : Bool :=
  (!(w == 16) || d == g.copy) && (!(w == 17) || d == g.zero)

def tariff (bs : List Piece) (g : Grid) : Tariff := fun w d =>
  if g.lock w d then total (g.model w d) (group bs w) else none

variable {bs : List Piece} {ds ws : List Nat} {g : Grid} {v i w : Nat} {p : Prices}

theorem locked (paid : fees (tariff bs g) ws ds = some v) (hit : ws[i]? = some w) :
    g.lock w (width ds i) := by
  induction ws generalizing i ds v with
  | nil => simp at hit
  | cons x xs ih =>
    obtain ⟨a,b,part,tail,_⟩ := plus_some.mp (show plus ((tariff bs g) x (ds.headD 0))
      (fees (tariff bs g) xs ds.tail) = some v from paid)
    cases i with
    | zero =>
      have eq : x = w := Option.some.inj hit
      subst x
      have first : width ds 0 = ds.headD 0 := by cases ds <;> rfl
      rw [first]
      rw [tariff] at part
      split at part
      · assumption
      · contradiction
    | succ i => simpa [width] using ih tail (i := i) hit

theorem columns (bs : List Piece) (shared : g = gridOf ds)
    (distinct : ws.Nodup) (fields : List Nat)
    (chosen : ∀ i w, ws[i]? = some w → width (placeLengths ds) w = width fields i) :
    selected (regular ds) ws bs = fees (tariff bs g) ws fields := by
  induction ws generalizing fields with
  | nil =>
    have empty : bs.filter (fun b => ([] : List Nat).contains b.value) = [] := by
      apply List.filter_eq_nil_iff.mpr;intros;simp
    rw [selected,empty,total,fees]
  | cons w ws ih =>
    obtain ⟨absent,rest⟩ := List.nodup_cons.mp distinct
    have eq : width (placeLengths ds) w = fields.headD 0 := by
      have h := chosen 0 w rfl
      cases fields <;> exact h
    have shared16 : width (placeLengths ds) 16 = g.copy := by rw [shared];rfl
    have shared17 : width (placeLengths ds) 17 = g.zero := by rw [shared];rfl
    have lock : g.lock w (fields.headD 0) := by
      simp only [Grid.lock,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_eq_eq_not,
        Bool.not_true,beq_iff_eq,beq_eq_false_iff_ne]
      constructor
      · by_cases h : w = 16
        · subst w;exact .inr (eq.symm.trans shared16)
        · exact .inl h
      · by_cases h : w = 17
        · subst w;exact .inr (eq.symm.trans shared17)
        · exact .inl h
    have direct : regular ds w = g.model w (fields.headD 0) w := by simp [regular,Grid.model,eq]
    have rep : regular ds (tag w) = g.model w (fields.headD 0) (tag w) := by
      by_cases same : tag w = w
      · rw [same];exact direct
      rw [Grid.model,ite_eq_right same]
      unfold tag
      split <;> simp [regular,shared16,shared17]
    rw [partition _ _ absent,fees,tariff,ite_eq_left lock,samePrice direct rep,ih rest fields.tail]
    intro i u mem
    simpa [width] using chosen (i+1) u (by simpa)

theorem order_facts : clOrder.length = 18 ∧ clOrder.Nodup ∧
    (List.range 18).all (fun w => clOrder.contains w) = true ∧
    clOrder.all (· < 18) = true := by decide +kernel

theorem position (ds : List Nat) (hit : clOrder[i]? = some w) :
    width (placeLengths ds) w = width ds i := by
  have low : w < 18 := of_decide_eq_true (List.all_eq_true.mp order_facts.2.2.2 _ (List.mem_of_getElem? hit))
  obtain ⟨le,rfl⟩ := List.getElem?_eq_some_iff.mp hit
  rw [width,placeLengths,List.getElem?_map,List.getElem?_range low]
  simp [order_facts.2.1.idxOf_getElem i le,width]

theorem match_grid (paid : fees (tariff bs g) clOrder ds = some v) : g = gridOf ds := by
  have a := locked paid (i := 8) (w := 16) rfl
  have b := locked paid (i := 6) (w := 17) rfl
  have u := position ds (i := 8) (w := 16) rfl
  have z := position ds (i := 6) (w := 17) rfl
  simp [Grid.lock] at a b
  unfold gridOf
  rw [u,z,a,b]

theorem separated (good : Good bs) (ds : List Nat) :
    total (regular ds) bs = fees (tariff bs (gridOf ds)) clOrder ds := by
  have all : bs.filter (fun b => clOrder.contains b.value) = bs := by
    apply List.filter_eq_self.mpr
    intro b h
    exact List.all_eq_true.mp order_facts.2.2.1 _
      (List.mem_range.mpr (by have := good b h;omega))
  have result := columns bs (g := gridOf ds) rfl order_facts.2.1 ds (fun _ _ h => position ds h)
  rw [selected,all] at result
  exact result

end RCompress.Brotli.Run
