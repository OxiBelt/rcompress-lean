import RCompress.Cost.QuotaTotal
import RCompress.Cost.BrotliSizes

namespace RCompress.Brotli.Rolling.Quota
open Wire

def Small (u : State) := u.demand ≤ u.stored.size+16777216

def Bounded (q : Nat) : Reply → Prop
  | .wait c => Small c.state ∧ c.out.size < q
  | .output o =>
    Small o.resume.state ∧ o.resume.out = #[] ∧
    q ≤ o.data.size ∧ o.data.size < q + 16777216

variable {k q : Nat} {u v : State} {s t : Resume.Stage} {sent : Bytes} {bs r : Bits}

theorem small_iff (ok : Rel sent u s) : Small u ↔ s.Within := by
  rw [Small,ok.demand,ok.size];rfl

theorem limit (ok : Rel sent u s) (small : Small u)
    (go : advance k u bs = .more v r) :
    Small v ∧ v.pending.size ≤ u.pending.size + 16777216 := by
  obtain ⟨hit,_,_⟩ := progressing ⟨_,_,ok⟩ go
  obtain ⟨_,run,next⟩ := simulates ok hit
  have align : (8-bs.length%8+bs.length)%8 = 0 := by omega
  obtain ⟨_,step,_⟩ := (Resume.read_iff align).mp run
  obtain ⟨done,budget⟩ := step.block ((small_iff ok).mp small)
  have a := ok.space.2.2
  have b := next.space.2.2
  exact ⟨(small_iff next).mpr done,by omega⟩

theorem drain (u : State) : u.drain.pending = #[] := by cases u <;> rfl

theorem bound {u : State} {s : Resume.Stage} (k q : Nat)
    (ok : Rel sent u s) (small : Small u) (under : u.pending.size < q)
    (bs : Bits) (live : Working u) : Bounded q (drive k q u bs live) := by
  rw [drive]
  split
  next x r hit =>
    obtain ⟨valid,enough⟩ := ready ok hit
    obtain ⟨_,rel,_⟩ := more ok (ordered hit)
    obtain ⟨well,len⟩ := limit ok small (ordered hit)
    have eq := congrArg List.length valid.emission.1
    rw [Bundle.length,Array.length_toList] at eq
    exact ⟨(small_iff (valid.endState rel)).mpr ((small_iff rel).mp well),
      valid.emission.2,enough,by change x.bundle.size < _;omega⟩
  next v r hit =>
    obtain ⟨rfl,rfl,_⟩ := paused live (pending hit)
    exact ⟨small,under⟩
  next v r hit =>
    obtain ⟨_,rel,_⟩ := more ok (pending hit)
    obtain ⟨well,len⟩ := limit ok small (pending hit)
    split
    next enough =>
      exact ⟨(small_iff rel.drain).mpr ((small_iff rel).mp well),drain v,
        enough,by change v.pending.size < _;omega⟩
    next no => exact bound k q rel well (Nat.lt_of_not_ge no) r _
termination_by measure k u bs
decreasing_by apply decrease live;apply pending;assumption

theorem offer (k : Nat) (c : Cursor) (small : Small c.state) (under : c.out.size < q) :
    Bounded q (pull k q c) := by
  obtain ⟨_,_,ok⟩ := c.live
  exact bound k q ok small under _ _

theorem parked (k : Nat) (pos : 0 < q) (c : Cursor) (out : LZ.Buffer)
    (small : Small c.state) (under : c.out.size < q) :
    let next := (collect k q c out).cursor
    Small next.state ∧ next.out.size < q := by
  have ok := offer k c small under
  rw [collect]
  split
  next stay => rw [stay] at ok;exact ok
  next o got =>
    rw [got] at ok
    exact parked k pos o.resume _ ok.1 (by rw [ok.2.1];exact pos)
termination_by measure k c.state c.suffix
decreasing_by apply (descent (q := q) _).1;assumption

theorem shrink_le (small : Small u) (xs : Bytes)
    (room : aligned u → xs.length ≤ left u) :
    Small (shrink u xs) ∧ (shrink u xs).pending.size ≤ u.pending.size + 16777216 := by
  cases u with
  | payload e b last kind =>
    cases kind <;> simp [Small,State.demand,State.stored,State.pending,shrink,aligned,
      Header.size,Bank.add,LZ.Tape.out_size,Bank.size,left] at * <;> omega
  | _ => exact ⟨small,Nat.le_add_right ..⟩

theorem clipped {c d : Cursor} {f : Resume.Cursor}
    (ok : Tracks sent c f) (safe : Raw.Safe k f) (small : Small c.state)
    (short : c.out.size < q) (eq : clip c = some d) :
    Small d.state ∧ d.out.size < q+16777216 := by
  rw [clip] at eq
  split at eq
  next raw =>
    dsimp only at eq
    split at eq
    next clean =>
      cases eq
      have le : (Raw.split c.suffix).2.length ≤ left c.state := by
        obtain ⟨u,bs,live⟩ := c
        obtain ⟨s,r⟩ := f
        obtain ⟨rel,rest⟩ := ok
        dsimp only at rel rest raw ⊢
        subst r
        obtain ⟨size,same⟩ := Raw.split_ok bs
        rw [same] at safe
        cases rel with
        | @payload _ _ _ _ _ kind _ =>
          cases kind with
          | raw =>
            exact Nat.le_of_lt (Raw.short (keep := true) safe.fit size clean safe.normal)
          | metadata =>
            exact Nat.le_of_lt (Raw.short (keep := false) safe.fit size clean safe.normal)
          | _ => contradiction
        | _ => contradiction
      obtain ⟨well,cap⟩ := shrink_le small (Raw.split c.suffix).2 (fun _ => le)
      exact ⟨well,Nat.lt_of_le_of_lt cap (Nat.add_lt_add_right short _)⟩
    next => contradiction
  next => cases eq;exact ⟨small,by omega⟩

theorem preserved {d after : Delivery} {xs : Bytes} {observe : Bytes → Option Bytes}
    (pos : 0 < q) (prior : Invariant k (some d) observe)
    (small : Small d.cursor.state) (clean : d.cursor.out = #[])
    (result : feed k q (some d) xs = some after) :
    Small after.cursor.state ∧ after.cursor.out = #[] := by
  refine ⟨?_,empty result⟩
  obtain ⟨f,track,safe,_⟩ := prior
  have limit : d.cursor.out.size < q := by rw [clean];exact pos
  simp only [feed,Option.bind_eq_bind,Option.bind_some] at result
  split at result
  next byPass =>
    obtain ⟨ready,got,eq⟩ := Option.bind_eq_some_iff.mp result
    cases eq
    unfold bypass at byPass
    obtain ⟨_,short⟩ := Bool.and_eq_true_iff.mp byPass
    have room := of_decide_eq_true short
    rw [Cursor.interior,ite_eq_left byPass] at got
    cases got
    have valid := (shrink_le small xs (fun _ => Nat.le_of_lt room)).1
    have apply {c : Cursor} (small : Small c.state) : Small c.drain.state := by
      obtain ⟨a,f,rel⟩ := c.live
      exact (small_iff rel.drain).mpr ((small_iff rel).mp small)
    exact apply (c := ⟨_,[],resized d.cursor.live xs⟩) valid
  next =>
    rw [finish] at result
    obtain ⟨ready,got,eq⟩ := Option.bind_eq_some_iff.mp result
    cases eq
    have marked := transfer k pos _ _ track xs
    obtain ⟨valid,lt⟩ := parked k pos (post d.cursor xs) d.sent small limit
    have well := (clipped marked (safe.next xs) valid lt got).1
    have yes := agrees (safe.next xs) marked
    rw [got] at yes
    obtain ⟨_,eq,_,_⟩ := yes
    exact (small_iff eq.drain.1).mpr ((small_iff eq.1).mp well)

theorem reachable (ctx : ContextTables) (src : Sources) (ext : Bool)
    (pos : 0 < q) (parts : List Bytes) {d : Delivery}
    (ok : parts.foldl (feed k q) (some ⟨#[],start ctx src ext⟩) = some d) :
    Small d.cursor.state ∧ d.cursor.out = #[] ∧
      d.cursor.state.stored.tape.base.cells.size = min d.cursor.state.window d.sent.size := by
  suffices go : ∀ parts : List Bytes, ∀ a b : Delivery,
      ∀ observation : Bytes → Option Bytes, Invariant k (some a) observation →
      Small a.cursor.state → a.cursor.out = #[] →
      parts.foldl (feed k q) (some a) = some b →
      Small b.cursor.state ∧ b.cursor.out = #[] ∧
        b.cursor.state.stored.tape.base.cells.size = min b.cursor.state.window b.sent.size by
    exact go parts _ _ _ (starts ..) (Nat.zero_le _) rfl ok
  intro ps
  induction ps with
  | nil =>
    intro a b f cover small clear reached
    cases reached
    obtain ⟨_,live,_,_⟩ := cover
    exact ⟨small,clear,by simpa using live.1.space.2.1⟩
  | cons x xs ih =>
    intro a b f cover small clear reached
    rw [List.foldl_cons] at reached
    cases hit : feed k q (some a) x with
    | none => rw [hit,dropped] at reached;contradiction
    | some z =>
      rw [hit] at reached
      obtain ⟨well,empty⟩ := preserved pos cover small clear hit
      have next := feed_ok pos cover x
      rw [hit] at next
      exact ih z b _ next well empty reached

end RCompress.Brotli.Rolling.Quota
