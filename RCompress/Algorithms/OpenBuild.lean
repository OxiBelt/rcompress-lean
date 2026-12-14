import RCompress.Cost.OpenBound

namespace RCompress.Deflate.Allocate
open Collect Splice

structure Segment where
  src : Array UInt8
  edit : Patch.Edit

def Segment.bytes (s : Segment) := s.edit.apply s.src.toList
def Segment.changed (s : Segment) := s.edit.touched s.src.size
def transmit (xs : List Segment) := xs.flatMap Segment.bytes
def edits (xs : List Segment) := (xs.map Segment.changed).sum

def emit (cap : Nat) (t : Ticket) (b : Bool) :=
  (t.write cap b).map (Segment.mk t.src)

def create (cap : Nat) (ts : List Ticket) (mask : List Bool) :=
  (ts.zip mask).mapM (fun u => emit cap u.1 u.2)

theorem next (cap : Nat) (t : Ticket) (b : Bool) (ts : List Ticket) (m : List Bool) :
    create cap (t::ts) (b::m) = do
      let x ← emit cap t b
      let xs ← create cap ts m
      return x::xs := by
  rw [create,List.zip_cons_cons,List.mapM_cons];rfl

variable {cap : Nat} {fs : List Entry} {mask : List Bool}

theorem generate (c : 0 < cap) (ok : Inputs fs) (size : mask.length = fs.length)
    (positive : ∀ g ∈ Marginal.select (costs (offers cap fs)) mask, 0 < g) :
    let ts := offers cap fs
    let chosen := Marginal.select (costs ts) mask
    ∃ es, create cap ts mask = some es ∧ es.length = fs.length ∧
      Open cap fs (transmit es) (edits es) ∧
      edits es = mandatory ts + chosen.length ∧
      (transmit es).length + chosen.sum = baseline ts := by
  induction fs generalizing mask with
  | nil =>
    cases mask with
    | nil => exact ⟨[],rfl,rfl,.done,rfl,rfl⟩
    | cons => simp at size
  | cons f fs ih =>
    obtain ⟨one,more⟩ := List.forall_mem_cons.mp ok
    cases mask with
    | nil => simp at size
    | cons b mask =>
      have len : mask.length = fs.length := Nat.succ.inj size
      have tail : ∀ g ∈ Marginal.select (costs (offers cap fs)) mask, 0 < g := by
        cases b
        · exact positive
        · intro g mem;exact positive g (List.mem_cons_of_mem _ mem)
      obtain ⟨ys,found,count,assembled,used,cost⟩ := ih more len tail
      obtain ⟨e,pad,hit,valid,wire,actual,touched,price⟩ := takeOne c one b
      let x := Segment.mk (ticket cap f).src e
      have built : create cap (offers cap (f::fs)) (b::mask) = some (x::ys) := by
        change create cap (ticket cap f::offers cap fs) (b::mask) = _
        rw [next,emit,hit,Option.map_some,Option.bind_eq_bind,Option.bind_some,found];rfl
      have link : x.bytes = _ := wire
      have changes : x.changed = _ := touched
      have bill : x.bytes.length + (if b then (ticket cap f).saved else 0) =
          (ticket cap f).start := by rw [link];exact price
      have pieces : Open cap (f::fs) (transmit (x::ys)) (edits (x::ys)) := by
        change Open cap _ (x.bytes++transmit ys) (x.changed+edits ys)
        rw [link,changes]
        exact .step valid assembled
      have mark : x.changed = (ticket cap f).debit + b.toNat := by
        rw [changes,actual]
        cases b
        · rfl
        · have gt : 0 < (ticket cap f).saved := positive _ List.mem_cons_self
          simp [EditBudget.useExtra,gt]
      refine ⟨_,built,by simp [count],pieces,?_⟩
      change x.changed + edits ys = mandatory (ticket cap f::offers cap fs) + _ ∧
        (x.bytes++transmit ys).length + _ = _
      cases b <;>
        simp only [offers,mandatory,baseline,costs,List.map_cons,List.sum_cons,
          List.length_cons,List.length_append,Marginal.select,Bool.false_eq_true,
          Bool.toNat_true,Bool.toNat_false,↓reduceIte] at * <;> omega

end RCompress.Deflate.Allocate
