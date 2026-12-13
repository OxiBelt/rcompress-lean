import RCompress.Algorithms.PriceCurve

namespace RCompress.Brotli.Run.Dual
open Deflate.Describe.Joint (Tariff Amount)

def point (d : Nat) (c : Amount) : Line :=
  match c with
  | none => ⟨1048576,0⟩
  | some pay => ⟨32*(pay+FlatCost.penalty d),Aux.slot d⟩

def column (f : Nat → Amount) := menu (fun d => .leaf (point d (f d)))

def together (R : Tariff) : List Nat → Curve
  | [] => .leaf ⟨0,0⟩
  | w::ws => .add (column (R w)) (together R ws)

def partition (bs : List Piece) :=
  Array.ofFn (fun s : Fin 18 => group bs s.val)

def cached (table : Array (List Piece)) (g : Grid) : Tariff := fun w d =>
  if g.lock w d then total (g.model w d) (table[w]?.getD []) else none

def model (bs : List Piece) : Curve :=
  let index := partition bs
  .add (menu fun a => together (cached index ⟨a,0⟩) positives)
    (menu fun b => together (cached index ⟨0,b⟩) [0,17])

def rightmost : Curve → Line
  | .leaf l => l
  | .add x y => (rightmost x).join (rightmost y)
  | .choose _ y => rightmost y

theorem line_value (d p : Nat) (c : Amount) : (point d c).value p = fee p d c := by
  cases c <;> simp [point,Line.value,fee]

theorem cached_eq (bs : List Piece) (g : Grid) (w : Nat) (lo : w < 18) :
    cached (partition bs) g w = tariff bs g w := by
  funext d
  simp [cached,partition,lo,tariff]

theorem compiled (p : Nat) (bs : List Piece) (g : Grid) (ws : List Nat)
    (bounded : ∀ i ∈ ws, i < 18) :
    (together (cached (partition bs) g) ws).value p = sum p (tariff bs g) ws := by
  induction ws with
  | nil => simp [together,Curve.value,Line.value,sum]
  | cons w ws ih =>
    obtain ⟨small,next⟩ := List.forall_mem_cons.mp bounded
    have row : sum p (tariff bs g) (w::ws) = lower p (tariff bs g) w + sum p (tariff bs g) ws := rfl
    rw [together,Curve.value,cached_eq _ _ _ small,column,value_menu,row,ih next]
    simp only [Curve.value,line_value,lower]

theorem exact (bs : List Piece) (p : Nat) : (model bs).value p = estimate p bs := by
  have pos : ∀ i ∈ positives, i < 18 := by decide +kernel
  have neg : ∀ i ∈ [0,17], i < 18 := by decide +kernel
  simp only [model,Curve.value,value_menu,compiled _ _ _ _ pos,compiled _ _ _ _ neg]
  rfl

theorem max_line (c : Curve) (p : Nat) : c.value p ≤ (rightmost c).value p := by
  induction c with
  | leaf => exact Nat.le_refl _
  | add _ _ ih ih' => rw [rightmost,Curve.value,combined];exact Nat.add_le_add ih ih'
  | choose x y _ ih => rw [rightmost,Curve.value];omega

theorem slots (R : Tariff) (ws : List Nat) :
    (rightmost (together R ws)).slots ≤ ws.length := by
  induction ws with
  | nil => exact Nat.le_refl _
  | cons w ws ih =>
    have upper : (point 5 (R w 5)).slots ≤ 1 := by
      cases R w 5
      · exact Nat.zero_le _
      · exact Nat.le_refl _
    change (point 5 (R w 5)).slots + (rightmost (together R ws)).slots ≤ ws.length+1
    omega

theorem volume (bs : List Piece) : (rightmost (model bs)).slots ≤ 18 := by
  exact Nat.add_le_add (slots _ positives) (slots _ [0,17])

theorem expense (R : Tariff) (ws : List Nat) : (together R ws).work = 6*ws.length+1 := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [together,Curve.work,column,menu_work _ (k := 1) (fun _ => rfl),ih,List.length_cons];omega

theorem probes (bs : List Piece) : (model bs).work = 660 := by
  simp only [model,Curve.work,menu_work _ (k := 6*positives.length+1) (fun _ => expense _ positives),
    menu_work _ (k := 6*[0,17].length+1) (fun _ => expense _ [0,17])]
  rfl

end RCompress.Brotli.Run.Dual
