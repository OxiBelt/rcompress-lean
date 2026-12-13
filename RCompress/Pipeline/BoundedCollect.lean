import RCompress.Pipeline.BoundedPoll

namespace RCompress.Brotli.Micro.Capped
open Wire Rolling

variable {k q : Nat} {f : Bytes → Option Bytes} {c : Cursor k} {out : LZ.Buffer}
  {d : Option (Sink k)} {z : Sink k}

theorem stopsReady {c : Cursor k} {out : LZ.Buffer} (size : Sound c.node) (hit : Micro.collect q c out = some z) :
    AtRest z.current := by
  have ok := readyPoll size q
  rw [← drives] at hit
  cases eq : Micro.poll q c with
  | failed => rw [eq] at hit;contradiction
  | parked done =>
    rw [eq] at hit ok
    cases hit;exact readyDrain ok
  | deliver data next =>
    rw [eq] at hit ok
    exact stopsReady (c := next ()) (out := data.send q 0 out) ok hit
termination_by score k c.node c.suffix
decreasing_by exact (decreases eq).2

structure Good (k : Nat) (d : Option (Sink k)) (f : Bytes → Option Bytes) : Prop where
  ok : Valid k d f
  bound : ∀ z, d = some z → Sound z.current.node ∧ Below z.current

theorem filtered (valid : Valid k d f) (ok : ∀ z, d = some z → AtRest z.current) :
    Good k (filter d) f := by
  cases d with
  | none => exact ⟨valid,by simp [filter]⟩
  | some a =>
    have parked := ok a rfl
    rw [filter];split
    next small =>
      exact ⟨valid,fun z eq => by cases eq;exact ⟨parked.1,small⟩⟩
    next large =>
      refine ⟨?_,by simp⟩
      intro input
      cases hit : f input with
      | none => rfl
      | some xs => exact (large (guarded parked valid hit)).elim

theorem packet (pos : 0 < q) (size : Sound c.node)
    (live : Same k out.toList f c.node c.suffix) :
    Good k (collect q c out) f := by
  rw [collect_eq];exact filtered (correctPacket pos _ _ live) (fun _ => stopsReady size)

def receive (q : Nat) (d : Option (Sink k)) (xs : Bytes) : Option (Sink k) :=
  d.bind fun state => collect q (beginPacket state.current xs) state.output

theorem extend (pos : 0 < q) (xs : Bytes) (ok : Good k d f) :
    Good k (receive q d xs) (fun input => f (xs++input)) := by
  cases d with
  | none => exact ⟨fun _ => ok.ok _,by simp [receive]⟩
  | some d =>
    obtain ⟨v,rel,eq,_⟩ := ok.ok
    apply packet pos (c := beginPacket d.current xs) (out := d.output) (ok.bound d rfl).1
    refine ⟨v,rel,?_⟩
    funext input
    rw [eq,Future,beginPacket,post,Future,unpack_append,List.append_assoc]

theorem start (ctx : ContextTables) (src : Sources) (ext : Bool) (k : Nat) :
    Good k (some ⟨#[],initial ctx src ext k⟩) (Resume.decode ctx src ext k) := by
  refine ⟨begins ..,fun z eq => ?_⟩
  cases eq;exact ⟨trivial,by cases ext <;> simp [Below,initial,limit]⟩

theorem packetized (pos : 0 < q) (parts : List Bytes) (ok : Good k d f) :
    Good k (parts.foldl (receive q) d) (fun xs => f (parts.flatten++xs)) := by
  induction parts generalizing d f with
  | nil => exact ok
  | cons x xs ih =>
    simpa only [List.foldl_cons,List.flatten_cons,List.append_assoc] using ih (extend pos x ok)

def run (ctx : ContextTables) (src : Sources) (ext : Bool) (k q : Nat) (parts : List Bytes) :=
  finalize (parts.foldl (receive q) (some ⟨#[],initial ctx src ext k⟩))

theorem exact (ctx : ContextTables) (src : Sources) (ext : Bool)
    (k : Nat) (pos : 0 < q) (parts : List Bytes) :
    run ctx src ext k q parts = Brotli.decode ctx src ext k parts.flatten := by
  rw [run,(packetized pos parts (start ctx src ext k)).ok.finish,List.append_nil,Resume.decode_eq]

end RCompress.Brotli.Micro.Capped
