import RCompress.Algorithms.Waves.ModeScan

namespace RCompress.LZ.Wave.Input

structure State (α : Type) where
  history : Nat
  credit : Nat
  data : α
  deriving Repr

variable {α : Type} (push : α → Op → α)

def copies (d : Nat) (s : α) : Nat → α
  | 0 => s
  | n+1 => copies d (push s (.back d)) n

def apply (s : α) : Token → α
  | .lit b => push s (.byte b)
  | .copy d n => copies push d s n

def step (p : Limits) (q : State α) (t : Token) : Option (State α) :=
  if t.size ≤ q.credit ∧ Legal p q.history t then
    some ⟨min p.window (q.history+t.size),q.credit-t.size,apply push q.data t⟩
  else none

def feed (p : Limits) (q : State α) (ts : List Token) := ts.foldlM (step push p) q

def packets (p : Limits) (q : State α) (parts : List (List Token)) :=
  parts.foldlM (feed push p) q

theorem copied (d : Nat) (s : α) (n : Nat) :
    copies push d s n = (List.replicate n (Op.back d)).foldl push s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [copies,List.replicate_succ,List.foldl_cons,ih]

theorem moved (s : α) (t : Token) : apply push s t = (spell t).foldl push s := by
  cases t with
  | lit => rfl
  | copy d n => exact copied push d s n

theorem clip (p : Limits) (h : Nat) (t : Token) :
    Legal p (min p.window h) t ↔ Legal p h t := by
  cases t with
  | lit => rfl
  | copy d n => simp only [Legal,Range];omega

theorem exact (p : Limits) (old k : Nat) (s : α) (ts : List Token) :
    feed push p ⟨min p.window old,k,s⟩ ts =
      if check p old k ts then
        some ⟨min p.window (old+(program ts).length),k-(program ts).length,
          (program ts).foldl push s⟩
      else none := by
  induction ts generalizing old k s with
  | nil => simp [program,feed,check]
  | cons t ts ih =>
    rw [feed,List.foldlM_cons,step]
    dsimp only
    by_cases yes : t.size ≤ k ∧ Legal p old t
    · rw [ite_eq_left ⟨yes.1,(clip ..).mpr yes.2⟩,Option.bind_eq_bind,Option.bind_some,
        show min p.window (min p.window old+t.size) = min p.window (old+t.size) by omega,
        moved]
      unfold feed at ih
      rw [ih,check]
      have e : program (t::ts) = spell t ++ program ts := rfl
      rw [e,List.length_append,List.foldl_append,spell_size]
      simp only [yes.1,yes.2,decide_true,Bool.true_and,Nat.add_assoc,Nat.sub_sub]
    · rw [ite_eq_right (by simpa only [clip] using yes)]
      rw [ite_eq_right (fun h => yes ⟨((cons ..).mp h).1,((cons ..).mp h).2.1⟩)]
      rfl

theorem regroup (p : Limits) (q : State α) (parts : List (List Token)) :
    packets push p q parts = feed push p q parts.flatten := by
  induction parts generalizing q with
  | nil => rfl
  | cons ts rest ih =>
    rw [packets,List.foldlM_cons,List.flatten_cons,feed,feed,List.foldlM_append]
    change (feed push p q ts).bind _ = (feed push p q ts).bind _
    cases feed push p q ts with
    | none => rfl
    | some u => exact ih u

end RCompress.LZ.Wave.Input

namespace RCompress.LZ.Wave.Input
open Wave.Local.Roll

def proposed (p : Limits) (m k : Nat) : List Token → Nat
  | [] => 0
  | t::ts =>
    if t.size ≤ k ∧ Legal p m t then t.size + proposed p (m+t.size) (k-t.size) ts else 0

theorem work (p : Limits) (m k : Nat) (ts : List Token) :
    proposed p m k ts ≤ k ∧ probes p m k ts + proposed p m k ts ≤ 2*k+1 := by
  have bound : proposed p m k ts ≤ k := by
    induction ts generalizing m k with
    | nil => exact Nat.zero_le _
    | cons t ts ih =>
      rw [proposed]
      split
      next yes => have := ih (m+t.size) (k-t.size);omega
      next => omega
  have := Wave.work p m k ts
  omega

/-- A source refusal is distinct from an unavailable schedule. -/
def estimate (menu : List Mode) (f : Fee) (p : Limits) (old k : Nat)
    (parts : List (List Token)) : Option (Nat × Option Nat) := do
  let cap := Local.widest menu
  let seed := (Local.start cap (Local.depth cap) menu,
    Register.begin (Register.bits f menu) cap,0)
  let sorted := Local.Skip.sorted f menu
  let update := Local.combine (fun z ages => Register.sumStep f z (Local.Skip.select sorted ages))
  let z ← packets update p ⟨min p.window old,k,seed⟩ parts
  let ready := z.credit == k || menu.any (fun m => decide (0 < m.width))
  return (z.credit,if ready then some z.data.2.2 else none)

theorem estimated (menu : List Mode) (f : Fee) (p : Limits) (old k : Nat)
    (parts : List (List Token)) :
    estimate menu f p old k parts =
    if check p old k parts.flatten then
      some (k-(program parts.flatten).length,Local.Skip.estimate menu f (program parts.flatten))
    else none := by
  simp only [estimate,regroup,exact]
  split
  next yes =>
    have eq : (k-(program parts.flatten).length == k) = (program parts.flatten).isEmpty := by
      rw [Bool.eq_iff_iff,beq_iff_eq,List.isEmpty_iff,← List.length_eq_zero_iff]
      have kept := complete (h := List.replicate old 0) (p := p) (k := k) (ts := parts.flatten)
        (by rw [List.length_replicate];exact yes)
      obtain ⟨_,run,fit⟩ := kept
      rw [size (accurate run)] at fit;omega
    simp only [Option.bind_eq_bind,Option.bind_some,eq]
    rfl
  next => rfl

theorem answer {menu : List Mode} {f : Fee} {p : Limits} {h v : Bytes}
    {parts : List (List Token)} {k : Nat} (valid : Expands p h parts.flatten v) (fit : v.length ≤ k) :
    estimate menu f p h.length k parts =
      some (k-v.length,(oracle menu f (program parts.flatten)).map (bill f)) := by
  rw [estimated,ite_eq_left (enough valid fit),Local.Skip.price_eq (accurate valid),
    DP.agrees,← size (accurate valid)]

end RCompress.LZ.Wave.Input
