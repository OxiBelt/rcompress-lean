import RCompress.Cost.QuotaWrites

namespace RCompress.Brotli.Rolling.Quota
open LZ

def transfers (k q : Nat) (c : Cursor) : Nat :=
  match _hit : pull k q c with
  | .wait _ => 0
  | .output o => writes q o.data 0 + transfers k q o.resume
termination_by measure k c.state c.suffix
decreasing_by exact (descent _hit).1

def ending (q : Nat) (c : Option Cursor) :=
  match c with
  | .none => 0
  | .some next => writes q (plain next) 0

def workload (k q : Nat) (d : Delivery) (xs : Bytes) :=
  if bypass d.cursor xs then ending q (d.cursor.interior k xs)
  else
    let a := post d.cursor xs
    transfers k q a + ending q (clip (collect k q a d.sent).cursor)

variable {k q : Nat} {a b : Delivery} {xs : Bytes}

theorem sentSize (pos : 0 < q) (x : Bundle) (out : Buffer) :
    (x.send q 0 out).size = out.size+x.size := by
  rw [← Array.length_toList,Bundle.sent q pos,List.drop_zero,List.length_append,
    Array.length_toList,Bundle.length]

theorem internal (k : Nat) (pos : 0 < q) (c : Cursor) (out : Buffer) :
    let n := (collect k q c out).sent.size
    2*out.size+(q+1)*transfers k q c ≤ 2*n ∧ n ≤ out.size+q*transfers k q c := by
  rw [transfers,collect]
  split
  next c got => split <;> first | simp;done | grind
  next o got =>
    split
    · grind
    next flag =>
      rw [got] at flag
      cases flag
      have h := internal k pos o.resume (o.data.send q 0 out)
      rw [sentSize pos] at h
      have left := middle pos (descent got).2
      have right := capacity pos o.data.size
      rw [count pos,Nat.sub_zero,Nat.mul_add,Nat.mul_add]
      omega
termination_by measure k c.state c.suffix
decreasing_by apply (descent (q := q) _).1;assumption

theorem boundary (pos : 0 < q) (endPoint : Cursor) (out : Buffer) :
    let written := ((plain endPoint).send q 0 out).size
    let t := ending q (some endPoint)
    2*out.size+(q+1)*t ≤ 2*written+(q-1) ∧ written ≤ out.size+q*t := by
  have left := last pos (plain endPoint).size
  have right := capacity pos (plain endPoint).size
  simp only [ending,sentSize pos,count pos,Nat.sub_zero]
  omega

theorem offered (pos : 0 < q) (done : feed k q (some a) xs = some b) :
    let t := workload k q a xs
    2*a.sent.size+(q+1)*t ≤ 2*b.sent.size+(q-1) ∧ b.sent.size ≤ a.sent.size+q*t := by
  simp only [feed,Option.bind_eq_bind,Option.bind_some] at done
  rw [workload]
  split at done
  next short =>
    rw [ite_eq_left short]
    cases got : a.cursor.interior k xs with
    | none => rw [got] at done;contradiction
    | some z => rw [got] at done;cases done;exact boundary pos z a.sent
  next long =>
    rw [ite_eq_right long]
    let c := post a.cursor xs
    let d := collect k q c a.sent
    change finish q d = some b at done
    rw [finish] at done
    cases got : clip d.cursor <;> rw [got] at done
    · contradiction
    next z =>
      cases done
      have h := internal k pos c a.sent
      have g := boundary pos z d.sent
      change 2*a.sent.size + (q+1)*(transfers k q c+ending q (clip d.cursor)) ≤ _ ∧
        _ ≤ a.sent.size+q*(transfers k q c+ending q (clip d.cursor))
      rw [got,Nat.mul_add,Nat.mul_add]
      dsimp only [d] at g ⊢
      omega

def total (k q : Nat) (a : Delivery) : List Bytes → Nat
  | [] => 0
  | x::parts =>
    match feed k q (some a) x with
    | none => 0
    | some b => workload k q a x + total k q b parts

theorem empty (done : feed k q (some a) xs = some b) : b.cursor.out = #[] := by
  simp only [feed,Option.bind_eq_bind,Option.bind_some] at done
  split at done
  · obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp done
    cases eq;exact Rolling.empty _
  · rw [finish] at done
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp done
    cases eq;exact Rolling.empty _

theorem dropped (k q : Nat) (parts : List Bytes) :
    parts.foldl (feed k q) none = none := by
  induction parts with
  | nil => rfl
  | cons x xs ih => exact ih

theorem bounds (pos : 0 < q) (parts : List Bytes) (clean : a.cursor.out = #[])
    (ok : parts.foldl (feed k q) (some a) = some b) :
    let t := total k q a parts
    b.cursor.out = #[] ∧ 2*a.sent.size+(q+1)*t ≤ 2*b.sent.size+parts.length*(q-1) ∧
      b.sent.size ≤ a.sent.size+q*t := by
  induction parts generalizing a with
  | nil => cases ok;simp [clean,total]
  | cons x xs ih =>
    rw [List.foldl_cons] at ok
    cases hit : feed k q (some a) x with
    | none => rw [hit,dropped] at ok;contradiction
    | some z =>
      rw [hit] at ok
      obtain ⟨closed,left,right⟩ := ih (empty hit) ok
      refine ⟨closed,?_⟩
      have h := offered pos hit
      simp only [total,hit,Nat.mul_add,List.length_cons,Nat.succ_mul] at *
      omega

theorem complete {ctx : ContextTables} {src : Sources} {ext : Bool} {parts : List Bytes}
    {bytes : Bytes} (pos : 0 < q) (done : decode ctx src ext k q parts = some bytes) :
    let t := total k q ⟨#[],start ctx src ext⟩ parts
    (q+1)*t ≤ 2*bytes.length+parts.length*(q-1) ∧ bytes.length ≤ q*t := by
  obtain ⟨b,ok,yes⟩ := Option.bind_eq_some_iff.mp done
  have res := bounds pos parts rfl ok
  rw [Delivery.final,res.1] at yes
  split at yes
  next =>
    cases yes
    simpa using res.2
  next => contradiction

end RCompress.Brotli.Rolling.Quota
