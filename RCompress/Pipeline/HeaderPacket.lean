import RCompress.Pipeline.HeaderConvert

namespace RCompress.Brotli.Micro.Split
open Wire Rolling

structure Client (k : Nat) where
  out : LZ.Buffer
  mode : Mode k

variable {k w q : Nat} {f : Bytes → Option Bytes} {sent : Bytes}
  {d : Option (Client k)} {m : Mode k} {s : Option (Sink k)} {out : LZ.Buffer}

def Valid (w : Nat) (f : Bytes → Option Bytes) : Option (Client k) → Prop
  | none => ∀ xs, f xs = none
  | some c => Resting w c.out.toList f c.mode

def complete (w : Nat) (s : Option (Sink k)) : Option (Client k) := do
  let x ← s
  let m ← convert w x.current
  return ⟨x.output,m⟩

def dispatch (w : Nat) (m : Mode k) (xs : Bytes) : Route k :=
  match m with
  | .plain c => .active (beginPacket c xs)
  | .staged x => retry w x xs

def respond (w q : Nat) (out : LZ.Buffer) : Route k → Option (Client k)
  | .fail => none
  | .wait m => some ⟨out,.staged m⟩
  | .active c => complete w (Capped.collect q c out)

def receive (w q : Nat) (d : Option (Client k)) (xs : Bytes) : Option (Client k) :=
  d.bind fun c => respond w q c.out (dispatch w c.mode xs)

def final (m : Mode k) : Bool :=
  match m with
  | .plain c => c.eof
  | .staged _ => false

def extra (m : Mode k) : Bytes :=
  match m with
  | .plain c => c.node.out.toList
  | .staged _ => []

def finish (d : Option (Client k)) : Option Bytes := do
  let c ← d
  if final c.mode then some (c.out.toList++extra c.mode) else none

theorem completeOK (room : 24 ≤ w) (ok : Capped.Good k s f) :
    Valid w f (complete w s) := by
  cases s with
  | none => exact ok.ok
  | some x =>
    have converted := convertOK room ok.ok (ok.bound x rfl).1 (ok.bound x rfl).2
    simp only [complete,Option.bind_eq_bind,Option.bind_some]
    cases hit : convert w x.current <;> rw [hit] at converted <;> exact converted

theorem dispatchOK (ok : Resting w sent f m) (xs : Bytes) :
    Correct w sent (fun ys => f (xs++ys)) (dispatch w m xs) := by
  cases m with
  | staged d => exact retryOK ok xs
  | plain c =>
    obtain ⟨⟨v,sim,rfl,_⟩,sound,_⟩ := ok
    refine ⟨sound,⟨v,sim,?_⟩⟩
    funext input;rw [Future,Future,beginPacket,post,unpack_append,List.append_assoc]

theorem respondOK {r : Route k} (pos : 0 < q) (room : 24 ≤ w) (ok : Correct w out.toList f r) :
    Valid w f (respond w q out r) := by
  cases r with
  | fail | wait => exact ok
  | active c => exact completeOK room (Capped.packet pos ok.1 ok.2)

theorem validPacket (pos : 0 < q) (room : 24 ≤ w) (ok : Valid w f d) (xs : Bytes) :
    Valid w (fun ys => f (xs++ys)) (receive w q d xs) := by
  cases d with
  | none => exact fun _ => ok _
  | some c => exact respondOK pos room (dispatchOK ok xs)

theorem Valid.eof (ok : Valid w f d) : finish d = f [] := by
  cases d with
  | none => exact (ok []).symm
  | some state =>
    obtain ⟨a,mode⟩ := state
    cases mode with
    | plain c => exact Idle.finish ok.1
    | staged delay => exact (Delayed.eof ok).symm

def initial (ctx : ContextTables) (src : Sources) (ext : Bool) (k : Nat) : Mode k :=
  .plain (Micro.initial ctx src ext k)

theorem initialized (ctx : ContextTables) (src : Sources) (ext : Bool) (k w : Nat) :
    Valid w (Resume.decode ctx src ext k) (some ⟨#[],initial ctx src ext k⟩) :=
  ⟨begins ..,trivial,Nat.zero_le _⟩

theorem extend (pos : 0 < q) (room : 24 ≤ w) (parts : List Bytes) (ok : Valid w f d) :
    Valid w (fun more => f (parts.flatten++more)) (parts.foldl (receive w q) d) := by
  induction parts generalizing f d with
  | nil => exact ok
  | cons x xs ih =>
    simpa only [List.foldl_cons,List.flatten_cons,List.append_assoc] using
      ih (validPacket pos room ok x)

def run (ctx : ContextTables) (src : Sources) (ext : Bool) (k w q : Nat) (parts : List Bytes) :=
  finish (parts.foldl (receive w q) (some ⟨#[],initial ctx src ext k⟩))

theorem exact (ctx : ContextTables) (src : Sources) (ext : Bool) (k : Nat)
    (pos : 0 < q) (room : 24 ≤ w) (parts : List Bytes) :
    run ctx src ext k w q parts = Brotli.decode ctx src ext k parts.flatten := by
  rw [run,(extend pos room parts (initialized ctx src ext k w)).eof,List.append_nil,Resume.decode_eq]

end RCompress.Brotli.Micro.Split
