import RCompress.Algorithms.Demand.BankBatch

namespace RCompress.LZ.Demand

/-- The planner emits descending cuts. A runner can reorder each group
    once, before beginning the bank traversal. -/
structure Runner (σ : Type) where
  order : List Query → List Query
  execute : σ → List Query → σ

namespace Bank

variable {α σ : Type} {bank : Bank α σ} {f : Bytes → α} {op : Updates α}
    {mode : Restore α} {p : Limits} {h x : Bytes} {ts : List Token} {c : σ} {roots : Set}
    {r : Runner σ} {cap : Nat}

def Suitable (bank : Bank α σ) (f : Bytes → α) (p : Limits) (cap : Nat) (r : Runner σ) :=
  ∀ {h t x s c}, Step p h t x → Within p (h.length+x.length) (Script.need s) →
    bank.Agrees f h (advance cap h.length t s).need c →
    bank.Agrees f (h++x) s.need (r.execute c (r.order (localJobs h.length t s)))

def defer (bank : Bank α σ) (op : Updates α) (m : Restore α) : Runner σ :=
  ⟨id,bank.batch op m⟩

theorem deferred (rule : Preserves op f) (ok : mode.Valid f)
    (room : p.window ≤ bank.retain) :
    bank.Suitable f p mode.width (bank.defer op mode) :=
  fun step => exactBatch rule ok step room

theorem grouped (safe : bank.Suitable f p cap r) (valid : Expands p h ts x)
    (target : Within p (h.length+x.length) roots)
    (ready : bank.Agrees f h (solve cap h.length ts roots).need c) :
    bank.Agrees f (h++x) roots
      (((stages cap h.length ts roots).groups.map r.order).foldl r.execute c) := by
  induction valid generalizing c with
  | nil => rw [List.append_nil];exact ready
  | @cons h t ts x y step rest ih =>
    rw [List.length_append,← Nat.add_assoc,← List.length_append] at target
    have need := required rest target cap
    rw [cons,← step.size,← List.length_append] at ready
    rw [stages_cons,← step.size,← List.length_append]
    have emitted := safe step (by rw [← List.length_append];exact need) ready
    have done := ih target emitted
    simp only [collect,advance,List.append_nil,List.map_cons,List.foldl_cons,stage_need]
    rw [← List.append_assoc]
    exact done

def staged (bank : Bank α σ) (op : Updates α) (runner : Runner σ)
    (seed : α) (init : σ) (h : Bytes) (n : Nat) (s : Batches) : Summary α :=
  let jobs := s.groups.map runner.order
  let (base,c) := bank.warm op seed init h
  let before := bank.read c base
  let after := jobs.foldl runner.execute c
  ⟨n-base,before,bank.read after n⟩

theorem staged_ok (rule : Preserves op f) (safe : bank.Suitable f p cap r)
    (valid : Expands p h ts x) (room : p.window ≤ bank.retain) (empty : σ) :
    bank.staged op r (f []) empty h (h.length+x.length)
      (stages cap h.length ts (last (h.length+x.length))) = meaning f h x := by
  have init := bank.ready rule valid room cap empty
  have goal := bank.grouped safe valid
    (roots := last (h.length+x.length)) (fun i mem => by rw [last_iff.mp mem];omega)
    init (h.length+x.length) (last_iff.mpr rfl)
  have setup := bank.warmed rule h empty
  have before := setup.2 h.length (Nat.sub_le ..) (Nat.le_refl _)
  rw [List.take_length] at before
  rw [List.take_of_length_le (by simp)] at goal
  simp only [Bank.staged,setup.1,before,goal,Nat.add_sub_cancel_left,meaning]

end Bank

variable {α : Type} {f : Bytes → α} {op : Updates α} {mode : Restore α} {p : Limits}

def route (p : Limits) (op : Updates α) (cap : Nat) (runner : Runner (Wheel α p.window))
    (seed : α) (h : Bytes) (k : Nat) (ts : List Token) : Option (Summary α) :=
  (scan p (h.length+k) h.length ts []).map fun (n,tasks) =>
    let s := group cap tasks (last n)
    (Wheel.bank α p.window).staged op runner seed (Wheel.new _ seed) h n s

theorem route_eq (rule : Preserves op f) (ok : mode.Valid f)
    {runner : Runner (Wheel α p.window)}
    (safe : (Wheel.bank α p.window).Suitable f p mode.width runner)
    (h : Bytes) (k : Nat) (ts : List Token) :
    route p op mode.width runner (f []) h k ts = run p op mode (f []) h k ts := by
  rw [route,run,prepare]
  cases e : scan p (h.length+k) h.length ts [] with
  | none => rfl
  | some pair =>
    obtain ⟨n,r⟩ := pair
    obtain ⟨x,valid,rfl,_,rfl⟩ := scan_iff.mp e
    rw [List.append_nil]
    exact congrArg some ((Bank.staged_ok rule safe valid (Nat.le_refl _) _).trans
      (Bank.correct rule ok valid (Nat.le_refl _) _).symm)

def phased (p : Limits) (op : Updates α) (mode : Restore α) :=
  route p op mode.width ((Wheel.bank α p.window).defer op mode)

theorem same_run (rule : Preserves op f) (ok : mode.Valid f)
    (p : Limits) (h : Bytes) (k : Nat) (ts : List Token) :
    phased p op mode (f []) h k ts = run p op mode (f []) h k ts :=
  route_eq rule ok (Bank.deferred rule ok (Nat.le_refl _)) h k ts

end RCompress.LZ.Demand
