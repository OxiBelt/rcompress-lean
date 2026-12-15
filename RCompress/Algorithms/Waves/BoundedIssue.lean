import RCompress.Algorithms.Waves.BandWitness
import RCompress.Reference.Stream

namespace RCompress.LZ.Wave.Rebase.Buffer

variable {h out : Bytes} {cap : Nat} {xs ys : List Op} {op : Op}

theorem kept (ok : ∀ d, op = .back d → d ≤ cap) :
    next (retain cap h) op = next h op := by
  cases op with
  | byte => rfl
  | back d =>
    have enough := ok d rfl
    rw [next,next,retain_length]
    by_cases live : 0 < d ∧ d ≤ h.length
    · rw [ite_eq_left (by omega),ite_eq_left live,retain,List.getElem?_drop,
        show h.length-cap+(min cap h.length-d) = h.length-d by omega]
    · rw [ite_eq_right (by omega),ite_eq_right live]

theorem suffix (room : demand xs ≤ cap) :
    execute (retain cap h) xs = execute h xs := by
  rw [demand_iff] at room
  induction xs generalizing h with
  | nil => rfl
  | cons op xs ih =>
    have step : ∀ d, op = .back d → d ≤ cap :=
      fun d eq => room d (List.mem_cons.mpr (.inl eq.symm))
    have rest (h : Bytes) := ih (h := h) (fun d hit => room d (List.mem_cons_of_mem _ hit))
    rw [execute,execute,kept step]
    cases x : next h op with
    | none => rfl
    | some byte =>
      have eq := rest (h := retain cap h ++ [byte])
      rw [retain_append,rest] at eq
      simp only [Option.bind_eq_bind,Option.bind_some,eq]

theorem space (room : demand (xs++ys) ≤ cap) :
    demand xs ≤ cap ∧ demand ys ≤ cap := by
  simp only [demand_iff,List.mem_append] at *
  exact ⟨fun d hit => room d (.inl hit),fun d hit => room d (.inr hit)⟩

structure State (α : Type) where
  history : Bytes
  todo : List Task
  count : Nat
  buffer : List Op
  sink : α
  deriving Repr

variable {α : Type} (emit : α → UInt8 → α)

def start (cap : Nat) (h : Bytes) (todo : List Task) (s : α) : State α :=
  ⟨retain cap h,todo,0,[],s⟩

def advance (menu : List Mode) (cap : Nat) (q : State α) (op : Op) : Option (State α) :=
  match q.todo with
  | [] => none
  | t::ts =>
    if (q.count ≠ 0 ∨ t.mode ∈ menu) ∧ t.lanes ≤ t.mode.width ∧ q.count < t.lanes then
      if q.count+1 < t.lanes then
        some { q with count := q.count+1, buffer := op::q.buffer }
      else
        (materialize q.history (op::q.buffer).reverse t.mode.stages).map fun part =>
          start cap (q.history++part) ts (part.foldl emit q.sink)
    else none

def push (menu : List Mode) (cap : Nat) (q : Option (State α)) (op : Op) :=
  q.bind (fun z => advance emit menu cap z op)

def Safe (cap : Nat) (menu : List Mode) (q : State α) :=
  q.history.length ≤ cap ∧ q.buffer.length = q.count ∧ q.count ≤ Local.widest menu-1 ∧
    (q.count ≠ 0 → ∀ t rest, q.todo = t::rest → t.mode ∈ menu)

theorem ready (cap : Nat) (menu : List Mode) (h : Bytes) (tasks : List Task) (s : α) :
    Safe cap menu (start cap h tasks s) := by
  exact ⟨by rw [start];dsimp only;rw [retain_length];exact Nat.min_le_left ..,rfl,Nat.zero_le _,fun nz => (nz rfl).elim⟩

end RCompress.LZ.Wave.Rebase.Buffer

namespace RCompress.LZ.Wave.Rebase.Buffer

variable {α : Type} (emit : α → UInt8 → α) {cap : Nat} {menu : List Mode} {q z : State α}
    {op : Op}

theorem preserve (initial : Safe cap menu q) (ok : advance emit menu cap q op = some z) :
    Safe cap menu z := by
  rw [advance] at ok
  cases eq : q.todo with
  | nil => rw [eq] at ok;contradiction
  | cons t ts =>
    rw [eq] at ok
    dsimp only at ok
    split at ok
    next valid =>
      have live := valid.1.elim (fun ne => initial.2.2.2 ne _ _ eq) id
      have small := (Local.contains _ _ live).1
      split at ok
      next fill =>
        cases ok
        refine ⟨initial.1,congrArg Nat.succ initial.2.1,by dsimp only;omega,?_⟩
        intro _ u rest found
        have same : t::ts = u::rest := found
        cases same
        exact live
      next done =>
        obtain ⟨part,_,rfl⟩ := Option.map_eq_some_iff.mp ok
        exact ready ..
    next => contradiction

theorem bounded {xs : List Op} {prior : Option (State α)}
    (initial : ∀ a, prior = some a → Safe cap menu a)
    (hit : xs.foldl (push emit menu cap) prior = some z) : Safe cap menu z := by
  induction xs generalizing prior with
  | nil => exact initial z hit
  | cons x xs ih =>
    apply ih (prior := push emit menu cap prior x) _ hit
    intro a eq
    obtain ⟨b,prev,next⟩ := Option.bind_eq_some_iff.mp eq
    exact preserve emit (initial b prev) next

theorem safe {h : Bytes} {todo : List Task} {s : α} (xs : List Op) (i : Nat)
    (hit : (xs.take i).foldl (push emit menu cap) (some (start cap h todo s)) = some z) :
    z.history.length ≤ cap ∧ z.buffer.length ≤ Local.widest menu-1 := by
  have good := bounded emit (by intro a eq;cases eq;exact ready ..) hit
  exact ⟨good.1,good.2.1 ▸ good.2.2.1⟩

end RCompress.LZ.Wave.Rebase.Buffer
