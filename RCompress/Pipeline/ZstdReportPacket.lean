import RCompress.Pipeline.ZstdStep

namespace RCompress.Zstd.Report
open Wire Incremental

def stop : Mode → Fault
  | .frames _ => .incompleteHeader
  | .payload _ => .incompleteBlock
  | .check _ => .incompleteChecksum

def eof : Cursor → Option Fault
  | .fresh s =>
    match s.mode with
    | .frames true => none
    | .frames false => some .empty
    | other => some (stop other)
  | .pending s _ => some (stop s.mode)

theorem eof_eq (p : Policy) (c : Cursor) : (eof c).isNone = (machine p).atEnd c := by
  rcases c with ⟨_,mode⟩|⟨_,_⟩
  · cases mode with
    | frames seen => cases seen <;> rfl
    | _ => rfl
  · rfl

def feed (p : Policy) (c : Cursor) : Bytes → Result (Cursor × Bytes)
  | [] => .ok (c,[])
  | b::bs => do
    let (u,x) ← step p c b
    let (v,y) ← feed p u bs
    return (v,x++y)

def attach (a : Bytes) (result : Result Bytes) : Result Bytes :=
  match result with
  | .ok xs => .ok (a++xs)
  | .error e => .error e

def close (c : Cursor) (data : Bytes) : Result Bytes :=
  match eof c with
  | none => .ok data
  | some e => .error e

def finish (p : Policy) (c : Cursor) (xs : Bytes) : Result Bytes := do
  let (u,y) ← feed p c xs
  close u y

def series (p : Policy) (c : Cursor) : List Bytes → Result Bytes
  | [] => close c []
  | xs::parts => do
    let (u,y) ← feed p c xs
    attach y (series p u parts)

def file (p : Policy) (k : Nat) := series p (Incremental.initial k)

theorem feed_eq (p : Policy) (c : Cursor) (xs : Bytes) :
    (feed p c xs).toOption = (machine p).feed c xs := by
  induction xs generalizing c with
  | nil => rfl
  | cons b xs ih =>
    simp only [feed,bind,step_eq,ih,Driver.feed,Option.bind_eq_bind]
    rfl

theorem okBind {α β : Type} (v : α) (f : α → Result β) :
    (Except.ok v >>= f) = f v := rfl

theorem pureBind {α β : Type} (v : α) (f : α → Result β) :
    ((pure v : Result α) >>= f) = f v := rfl

theorem errorBind {α β : Type} (e : Fault) (f : α → Result β) :
    (Except.error e >>= f) = Except.error e := rfl

theorem append (p : Policy) (c : Cursor) (xs ys : Bytes) :
    feed p c (xs++ys) = (do
      let (u,a) ← feed p c xs
      let (v,b) ← feed p u ys
      return (v,a++b)) := by
  induction xs generalizing c with
  | nil => rw [List.nil_append,feed];simp only [okBind];cases feed p c ys <;> rfl
  | cons b xs ih =>
    rw [List.cons_append,feed,feed]
    cases step p c b with
    | error => rfl
    | ok pair =>
      obtain ⟨u,a⟩ := pair
      simp only [okBind,ih]
      cases feed p u xs with
      | error => rfl
      | ok pair =>
        obtain ⟨v,t⟩ := pair
        simp only [okBind,pureBind]
        cases feed p v ys with
        | error => rfl
        | ok pair =>
          obtain ⟨w,c⟩ := pair
          change Except.ok (w,a++(t++c)) = Except.ok (w,a++t++c)
          rw [List.append_assoc]

theorem partition (p : Policy) (c : Cursor) (parts : List Bytes) :
    series p c parts = finish p c parts.flatten := by
  induction parts generalizing c with
  | nil => rfl
  | cons x xs ih =>
    rw [series,List.flatten_cons,finish,append]
    cases feed p c x with
    | error => rfl
    | ok pair =>
      obtain ⟨u,a⟩ := pair
      simp only [okBind,ih,finish]
      cases feed p u xs.flatten with
      | error => rfl
      | ok pair =>
        obtain ⟨v,b⟩ := pair
        change attach a (close v b) = close v (a++b)
        rw [close,close];cases eof v <;> rfl

theorem exact (p : Policy) (k : Nat) (parts : List Bytes) :
    (file p k parts).toOption = Zstd.decode p k parts.flatten := by
  rw [file,partition,← Incremental.file_eq p k parts,Incremental.partition,finish,bind,feed_eq]
  rw [Incremental.initial,Incremental.consume,Driver.consume,Driver.finish]
  simp only [Option.bind_eq_bind]
  cases (machine p).feed (.fresh ⟨k,.frames false⟩) parts.flatten with
  | none => rfl
  | some pair =>
    obtain ⟨u,a⟩ := pair
    simp only [Option.bind_some,close,← eof_eq]
    cases eof u <;> rfl

end RCompress.Zstd.Report
