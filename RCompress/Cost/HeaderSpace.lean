import RCompress.Pipeline.HeaderPacket

namespace RCompress.Brotli.Micro.Split
open Wire Rolling

variable {k w q : Nat} {m z : Mode k} {c d : Cursor k} {f : Bytes → Option Bytes}
  {xs : Bytes} {a : AtCode k} {bits : Bits} {sent : Bytes} {b : Client k}

def Mode.node : Mode k → Node
  | .plain c => c.node
  | .staged d => d.start.node

def Mode.unread : Mode k → Bits
  | .plain c => c.suffix
  | .staged d => d.bits

def ceiling (w : Nat) := max 222 (w-1)

theorem saved (ok : Resting w sent f m) : m.unread.length ≤ ceiling w := by
  cases m with
  | plain c => exact Nat.le_trans ok.2.2 (Nat.le_max_left ..)
  | staged d =>
    obtain ⟨_,_,_,_,permit,_⟩ := ok
    exact Nat.le_trans (show d.bits.length ≤ w-1 from Nat.le_sub_one_of_lt permit.short)
      (Nat.le_max_right ..)

theorem bounded {old : Option (Client k)} (ok : Valid w f old) (pos : 0 < q)
    (room : 24 ≤ w) (parts : List Bytes) (hit : parts.foldl (receive w q) old = some b)
    (more : Bytes) :
    b.mode.unread.length ≤ ceiling w ∧
      (b.mode.unread++unpack more).length ≤ ceiling w + 8*more.length := by
  have after := extend pos room parts ok
  rw [hit] at after
  have bound := saved after
  exact ⟨bound,by rw [List.length_append,unpack_length];exact Nat.add_le_add_right bound _⟩

theorem lowerFit (ok : Space.Fits q a.node) (eq : lower w a bits = some m) :
    Space.Fits q m.node := by
  rw [lower] at eq
  split at eq
  · cases eq;exact ok
  · contradiction

theorem convertFit (ok : Space.Fits q c.node) (hit : convert w c = some m) :
    Space.Fits q m.node := by
  rw [convert] at hit
  split at hit
  next _ _ _ _ eq =>
    rw [eq] at ok;apply lowerFit _ hit;exact ok
  next => cases hit;exact ok

def Fit (q : Nat) : Route k → Prop
  | .fail => True
  | .wait d => Space.Fits q d.start.node
  | .active c => Space.Fits q c.node

theorem routeFit (ok : Space.Fits q a.node) (t : Trial) :
    Fit q (route a t) := by
  rw [route];split
  · trivial
  · exact ok
  · exact ok

theorem dispatchFit (ok : Space.Fits q m.node) (xs : Bytes) (w : Nat) :
    Fit q (dispatch w m xs) := by
  cases m with
  | plain => exact ok
  | staged d => exact routeFit (a := d.start) ok _

theorem releaseFit (pos : 0 < q) (ok : Space.Fits q c.node)
    (hit : Capped.poll q c = .parked d) (compact : convert w d.drain = some m) :
    d.node.out.size < q ∧ Space.Fits q m.node :=
  ⟨(Capped.parked ok pos hit).1,convertFit (Capped.parked ok pos hit).2.1 compact⟩

theorem collectFit {out : LZ.Buffer} {s : Sink k} {c : Cursor k}
    (pos : 0 < q) (ok : Space.Fits q c.node) (got : Capped.collect q c out = some s) :
    Space.Fits q s.current.node := by
  rw [Capped.collect] at got
  split at got
  · contradiction
  next d hit =>
    cases got
    exact (Capped.parked ok pos hit).2.1
  next data after hit =>
    exact collectFit pos (Capped.next ok pos hit).2.1 got
termination_by score k c.node c.suffix
decreasing_by rename_i seen;exact (decreases (Capped.delivery seen)).2

theorem respondFit {out : LZ.Buffer} {r : Route k} (pos : 0 < q) (ok : Fit q r)
    (hit : respond w q out r = some b) : Space.Fits q b.mode.node := by
  cases r with
  | fail => contradiction
  | wait => cases hit;exact ok
  | active c =>
    simp only [respond,complete,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff] at hit
    obtain ⟨s,got,z,cut,eq⟩ := hit
    cases eq
    exact convertFit (collectFit pos ok got) cut

theorem output {state : Client k} (pos : 0 < q) (ok : Space.Fits q state.mode.node)
    (parts : List Bytes) (hit : parts.foldl (receive w q) (some state) = some b) :
    Space.Fits q b.mode.node := by
  induction parts generalizing state with
  | nil => cases hit;exact ok
  | cons part parts ih =>
    rw [List.foldl_cons,receive,Option.bind_some] at hit
    cases step : respond w q state.out (dispatch w state.mode part) with
    | some v =>
      rw [step] at hit
      exact ih (respondFit pos (dispatchFit ok _ _) step) hit
    | none =>
      rw [step] at hit
      have bad : parts.foldl (receive w q) (none : Option (Client k)) = none := by
        clear hit ih
        induction parts with
        | nil => rfl
        | cons => assumption
      rw [bad] at hit;contradiction

end RCompress.Brotli.Micro.Split
