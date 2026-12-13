import RCompress.Algorithms.AuxSelect
import RCompress.Formats.Brotli.Store

namespace RCompress.Brotli.Run.Aux
open Wire PrefixCode

def realize (bs : List Piece) (o : Offer) : Option Bits := do
  let c ← buildCL o.skip o.es
  let ops ← spell (quote c o.ds) bs
  return witness o.skip o.es c ops

def write (ws : List Nat) : Option Bits :=
  let bs := pieces 8 ws
  (choose bs).bind (realize bs)

/-- Admissibility of explicit main widths with implicit trailing zeros. -/
structure Input (limit : Nat) (ws : List Nat) : Prop where
  size : ws.length ≤ limit
  bound : ∀ i ∈ ws, i ≤ 15
  full : used ws 15 = 32768
  last : Closed ws

variable {limit : Nat} {ws : List Nat} {o : Offer} {xs : Bits} {c : Code}

theorem Input.fits (ok : Input limit ws) : Fits ws 15 :=
  ⟨Nat.le_of_eq ok.full,ok.bound⟩

def book {limit : Nat} {ws : List Nat} (ok : Input limit ws) :=
  Code.regular (fastBook .shorterFirst ws ok.fits)

theorem fill_book (ok : Input limit ws) : complete 15 ws = some (book ok) := by
  rw [complete,dite_eq_left ok.fits,ite_eq_left (show used ws 15 = 2^15 from ok.full)]
  rfl

theorem starts (ws : List Nat) : Starts {} ws := by
  intro w _
  simp [Run.fresh]

theorem emit (ok : Input limit ws) (quoted : Quoted (pieces 8 ws) o c) :
    ∃ xs, realize (pieces 8 ws) o = some xs ∧
      (prefixCode limit).accepts (book ok) xs ∧ xs.length = o.price := by
  obtain ⟨mode,built,read,active,n,fee,cost⟩ := quoted
  rw [total_bill (pieces_good 8 ws ok.bound)] at fee
  obtain ⟨ops,hit,rfl⟩ := Option.map_eq_some_iff.mp fee
  obtain ⟨provided,t,run⟩ := (solve _ {} ws (by decide) ok.bound (starts ws)).sound ops hit
  have on := (availability active).mp provided
  refine ⟨witness o.skip o.es c ops,?_,?_,?_⟩
  · simp [realize,built,hit]
  · have command := run.read on ok.size ok.last []
    rw [mass_eq ok.bound,ok.full,List.append_nil] at command
    have start := (lengthCode o.skip).run_append (accept_of_run read) (encode c ops)
    have lo : o.skip < 2^2 := by have := skip_size mode;omega
    have ne : o.skip ≠ 1 := by simp [skips] at mode;omega
    apply accept_of_run
    simp only [prefixCode,Grammar.run_bind,Grammar.run_field,witness,List.append_assoc,
      readLow_emit lo,Option.bind_some,ne,↓reduceIte,complex,start,command,Grammar.requireSome,
      fill_book ok,Grammar.run_pure]
  · rw [witness,List.length_append,List.length_append,low_length,charged active provided,cost]

/-- A feasible incumbent for every input. It uses four bits for
    each of the sixteen direct symbols, with neither repeat available. -/
def raw := clOrder.map (fun i => if i < 16 then 4 else 0)

theorem raw_properties :
    raw.length = 18 ∧ Small raw ∧ area raw = 32 ∧ (fields raw).length = 36 ∧
    (List.range 16).all (fun i => regular raw i == some 4) = true := by
  have result : raw.length = 18 ∧ raw.all (· < 6) = true ∧ area raw = 32 ∧
      (fields raw).length = 36 ∧
      (List.range 16).all (fun i => regular raw i == some 4) = true := by decide +kernel
  simpa [Small] using result

def plain (ws : List Nat) := ws.map (fun w => Op.mk w 0)

theorem plain_ok (fit : ∀ i ∈ ws, i ≤ 15) (r : Repetition) :
    Offered (regular raw) (plain ws) ∧ charge (regular raw) (plain ws) = 4*ws.length ∧
    ∃ t, Expands r (plain ws) ws t := by
  induction ws generalizing r with
  | nil => exact ⟨by simp [Offered,plain],rfl,_,.nil _⟩
  | cons w ws ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp fit
    have h : regular raw w = some 4 := beq_iff_eq.mp (List.all_eq_true.mp
      raw_properties.2.2.2.2 w (List.mem_range.mpr (by omega)))
    obtain ⟨allowed,paid,t,ok⟩ := ih tail (cleared r w)
    have no : extraBits w = 0 := by unfold extraBits;split <;> first | omega | split <;> omega
    refine ⟨List.forall_mem_cons.mpr ⟨by simp [h],allowed⟩,?_,t,?_⟩
    · change (amount (regular raw) w).getD 0 + charge (regular raw) (plain ws) = _
      simp [paid,amount,h,no,Nat.mul_succ,Nat.add_comm]
    · have step := (direct_ok r 1 head).append (show Expands (after r w 1) _ _ _ from ok)
      exact step

theorem incumbent (ok : Input limit ws) :
    ∃ y ∈ candidates (pieces 8 ws), y.price ≤ 38+4*ws.length := by
  obtain ⟨allowed,paid,t,program⟩ := plain_ok ok.bound {}
  obtain ⟨ops,hit,cheap⟩ := (solve _ {} _ (by decide) ok.bound (starts ws)).cover _ _ allowed program
  let y : Offer := ⟨0,raw,2+(fields raw).length + charge (regular raw) ops⟩
  obtain ⟨len,small,full,header,_⟩ := raw_properties
  have valid : Regular (pieces 8 ws) y := by
    refine ⟨by change 0 ∈ skips;decide,by change raw.length ≤ 18;omega,small,full,_,?_,rfl⟩
    change total (regular raw) (pieces 8 ws) = _
    rw [total_bill (pieces_good 8 ws ok.bound),hit];rfl
  obtain ⟨z,mem,better⟩ := covers (pieces_good 8 ws ok.bound) valid
  dsimp only [y] at better
  exact ⟨z,List.mem_append_right _ mem,by omega⟩

theorem minimum (ok : Input limit ws) :
    ∃ xs, write ws = some xs ∧ (prefixCode limit).accepts (book ok) xs ∧
      xs.length ≤ 38+4*ws.length ∧ ∀ y ∈ candidates (pieces 8 ws), xs.length ≤ y.price := by
  obtain ⟨y,mem,low⟩ := incumbent ok
  have ne := List.ne_nil_of_mem mem
  let x := (candidates (pieces 8 ws)).minOn Offer.price ne
  have best (z : Offer) (hit : z ∈ candidates (pieces 8 ws)) : x.price ≤ z.price :=
    List.apply_minOn_le_of_mem hit
  obtain ⟨c,quote⟩ := quoted (o := x) (pieces_good 8 ws ok.bound) List.minOn_mem
  obtain ⟨xs,result,accepted,size⟩ := emit ok quote
  have choice : choose (pieces 8 ws) = some x := List.minOn?_eq_some_minOn ne
  exact ⟨xs,by simp [write,choice,result],accepted,
    by rw [size];exact Nat.le_trans (best y mem) low,by rw [size];exact best⟩

end RCompress.Brotli.Run.Aux
