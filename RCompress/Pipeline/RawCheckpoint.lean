import RCompress.Spec.RawReady
import RCompress.Pipeline.RollingPreview

namespace RCompress.Brotli.Rolling
open Wire

def aligned : State → Bool
  | .payload _ _ _ (.raw _) | .payload _ _ _ (.metadata _) => true
  | _ => false

def shrink (s : State) (xs : Bytes) : State :=
  match s with
  | .payload e b last (.raw n) => .payload e (b.add xs) last (.raw (n-xs.length))
  | .payload e b last (.metadata n) => .payload e b last (.metadata (n-xs.length))
  | _ => s

theorem resized {s : State} (ok : Working s) (xs : Bytes) : Working (shrink s xs) := by
  obtain ⟨a,f,rel⟩ := ok
  cases rel with
  | @payload _ _ _ _ _ kind valid =>
    cases kind with
    | raw => exact ⟨_,_,.payload (valid.add xs)⟩
    | _ => exact ⟨_,_,.payload valid⟩
  | _ => simp only [shrink];unfold Working;exact ⟨_,_,by constructor <;> assumption⟩

def clip (c : Cursor) : Option Cursor :=
  if aligned c.state then
    let (pad,xs) := Raw.split c.suffix
    if Raw.valid pad then some ⟨shrink c.state xs,[],resized c.live xs⟩ else none
  else some c

def Agrees (k : Nat) (sent : Bytes) (d : Option Cursor) (f : Resume.Cursor) :=
  match d with
  | none => ∀ input, Raw.future k f input = none
  | some c => ∃ g, Tracks sent c g ∧ Raw.Safe k g ∧
      ∀ input, Raw.future k f input = Raw.future k g input

variable {k : Nat} {sent : Bytes} {c : Cursor} {f : Resume.Cursor}

theorem normalized {b : Bank} {e : Environment} {last : Bool} {n : Nat} {h : History}
    (keep : Bool) (bs : Bits) (ok : b.Valid (capacity e) sent h)
    (safe : Raw.Safe k ⟨Raw.pending keep e h last n,bs⟩)
    (live : Working (.payload e b last (Raw.rawKind keep n))) :
    Agrees k sent (clip ⟨.payload e b last (Raw.rawKind keep n),bs,live⟩)
      ⟨Raw.pending keep e h last n,bs⟩ := by
  let pad := (Raw.split bs).1
  let xs := (Raw.split bs).2
  obtain ⟨small,same⟩ := Raw.split_ok bs
  have on : aligned (.payload e b last (Raw.rawKind keep n)) = true := by cases keep <;> rfl
  rw [clip];dsimp only
  rw [ite_eq_left on]
  rw [same] at safe
  split
  next clean =>
    obtain ⟨stay,eq⟩ := safe.prefix small clean
    refine ⟨_,?_,stay,fun input => ?_⟩
    · cases keep
      · exact ⟨.payload ok,rfl⟩
      · exact ⟨.payload (ok.add xs),rfl⟩
    · exact (congrArg (fun r => Raw.future k ⟨Raw.pending keep e h last n,r⟩ input) same).trans (eq input)
  next bad =>
    intro input
    rw [same];exact Raw.invalid safe.fit small _ _ bad

theorem unclipped (safe : Raw.Safe k f) (track : Tracks sent c f) (other : aligned c.state = false) :
    Agrees k sent (clip c) f := by
  rw [clip,other];exact ⟨f,track,safe,fun _ => rfl⟩

theorem agrees (safe : Raw.Safe k f) (track : Tracks sent c f) :
    Agrees k sent (clip c) f := by
  obtain ⟨u,x,l⟩ := c
  obtain ⟨s,y⟩ := f
  obtain ⟨rel,eq⟩ := track
  dsimp only at rel eq;subst y
  cases rel with
  | @payload _ _ _ _ _ kind valid =>
    cases kind with
    | raw => exact normalized true _ valid safe l
    | metadata => exact normalized false _ valid safe l
    | _ => exact unclipped safe ⟨.payload valid,rfl⟩ rfl
  | _ => exact unclipped safe ⟨by constructor <;> assumption,rfl⟩ rfl

end RCompress.Brotli.Rolling
