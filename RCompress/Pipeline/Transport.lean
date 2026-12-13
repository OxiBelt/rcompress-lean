import RCompress.Pipeline.FuseDrive

namespace RCompress.LZ.Flow
open Wire

structure Port (σ H : Type) where
  mark : Machine.Packed σ
  history : H
  left : Nat

inductive Reply (σ H : Type) where
  | error (why : Failure)
  | more (out : Bytes) (next : Port σ H)
  | done (out : Bytes) (left : Nat) (tail : Bytes)

variable {σ H : Type}

def Reply.prepend (before : Bytes) : Reply σ H → Reply σ H
  | .error why => .error why
  | .more out next => .more (before++out) next
  | .done out k tail => .done (before++out) k tail

def Reply.observe : Reply σ Ring → Reply σ Bytes
  | .error why => .error why
  | .more out next => .more out ⟨next.mark,next.history.retained,next.left⟩
  | .done out k tail => .done out k tail

def Context.save (s : Context σ) : Port σ Ring :=
  ⟨Machine.store s.cursor,s.tape.release.base,s.left⟩

def Port.context (s : Port σ Ring) : Context σ :=
  ⟨s.mark.cursor,⟨s.history,#[]⟩,s.left⟩

def close : Stage σ → Reply σ Ring
  | .error why => .error why
  | .more s => .more s.tape.out.toList s.save
  | .done t k tail => .done t.out.toList k tail

def packet (m : Machine σ Token) (e : Tape.Engine) (p : Limits) (width : Nat)
    (s : Port σ Ring) (xs : Bytes) := close (execute m e p width s.context xs)

def start (c : Machine.Cursor σ) (p : Limits) (h : Bytes) (k : Nat) : Port σ Ring :=
  ⟨Machine.store c,Ring.start p.window h,k⟩

theorem store_eq (c : Machine.Cursor σ) : (Machine.store c).cursor = c := by
  simp [Machine.store,Machine.Packed.cursor]

theorem save_eq (s : Context σ) : s.save.context = {s with tape := s.tape.release} := by
  simp only [Port.context,Context.save,store_eq]
  rfl

theorem prepend_nil (r : Reply σ H) : r.prepend [] = r := by cases r <;> simp [Reply.prepend]

theorem prepend_add (r : Reply σ H) (a b : Bytes) :
    (r.prepend b).prepend a = r.prepend (a++b) := by
  cases r <;> simp [Reply.prepend,List.append_assoc]

theorem close_eq (s : Context σ) (m : Machine σ Token) (v : Machine.Batch σ Token)
    (k : Nat) (a h : Bytes) (ok : s.tape.Holds k h) (left : Nat) :
    (close (classify m v (s.tape.append a) left)).observe =
      ((close (classify m v (s.tape.release.append a) left)).observe).prepend s.tape.out.toList := by
  have first := (ok.append a).retain
  have second := (ok.release.append a).retain
  rw [classify,classify]
  split
  · simp [close,Reply.observe,Reply.prepend,Tape.out_append,Tape.release]
  split
  · simp only [close,Reply.observe,Reply.prepend,Context.save,first,second,Tape.out_append]
    simp [Tape.release]
  · rfl

theorem reset (m : Machine σ Token) (p : Limits) (s : Context σ) (h : Bytes)
    (ok : s.tape.Holds p.window h) (e f : Tape.Engine) (ys : Bytes) :
    (close (ideal m e p s ys)).observe =
      (close (ideal m f p s.save.context ys)).observe.prepend s.tape.out.toList := by
  rw [save_eq]
  simp only [ideal,applyBatch,Tape.run_eq ok,Tape.run_eq ok.release]
  cases feed p (LZ.start p h s.left) (m.drain s.cursor.state (s.cursor.pending++unpack ys)).output with
  | error => rfl
  | ok val =>
    obtain ⟨a,k⟩ := val
    exact close_eq s m _ _ _ _ ok _

end RCompress.LZ.Flow
