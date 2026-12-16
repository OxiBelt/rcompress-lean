import RCompress.Formats.Zstd.Reverse.ChoiceSearch
import RCompress.Formats.Zstd.Joint.PhysicalMenu

namespace RCompress.Zstd.Backward.Search.Wire
open LZ LZ.Wave LZ.Wave.Joint

inductive Action where
  | plain
  | compressed (plan : AnswerRow)
  deriving Repr, DecidableEq

/-- Count a transmitted block including its three-byte header. -/
def fee (r : Query) : Action → Price
  | .plain => ((selectBlock true r.task.source).bytes.length,Direct.Immediate.issues r.task.width r.task.source)
  | .compressed x => (3+(view x).1,(view x).2)

def emit (r : Query) (old : Tracks) (last : Bool) : Action → Block × Tracks
  | .plain => (selectBlock last r.task.source,{old with repeats := r.start})
  | .compressed x =>
    let o := Search.offer old r x
    (o.block last,o.next)

def direct (r : Query) : Action → Option Bytes
  | .plain =>
    let ops := Direct.Immediate.ops r.task.source
    perform [Direct.mode r.task.width] [] ops (Direct.plan r.task.width ops)
  | .compressed x => x.run r.task.width r.task.work.cap []

def smaller (r : Query) (x : AnswerRow) :=
  decide ((view x).1 < (selectBlock true r.task.source).payload.length)

def menu (s : Solver) (r : Query) :=
  Action.plain :: (((s.solve r).filter (smaller r)).map Action.compressed)

variable {r : Query} {s : Solver} {x : AnswerRow} {a : Action}

theorem contains : Action.compressed x ∈ menu s r ↔
    x ∈ s.solve r ∧ (view x).1 < (selectBlock true r.task.source).payload.length := by
  simp [menu,smaller]

theorem fits (small : r.task.source.length ≤ 131072) (inside : Action.compressed x ∈ menu s r) :
    (view x).1 ≤ 131072 := by
  have low := (contains.mp inside).2
  have plain := select_no_larger true r.task.source
  rw [Block.length] at plain
  omega

theorem emitted (wide : 0 < r.task.width) (small : r.task.source.length ≤ 131072)
    (hit : a ∈ menu s r) (old : Tracks) (last : Bool) (rule : WindowRule) (h : Bytes) :
    let b := emit r old last a
    b.1.Valid 131072 ∧ b.1.last = last ∧ Part (Group.ctx rule) {old with repeats := r.start} h b.1 r.task.source b.2 ∧
      b.1.bytes.length = (fee r a).1 ∧ direct r a = some r.task.source := by
  cases a with
  | plain =>
    exact ⟨select_valid last small,select_last ..,.raw (select_plain last r.task.source) small,
      Zstd.Joined.Stored.Wire.plain_cost ..,(Direct.Immediate.optimal wide r.task.source).2.2⟩
  | compressed x =>
    have ⟨valid,price,run⟩ := s.result wide small (contains.mp hit).1 old
    have size := fits small hit
    have physical : ((offer old r x).block last).Valid 131072 := by
      simpa [Block.Valid,offer,Group.Offer.block,Block.extent,blockLimit,price] using size
    exact ⟨physical,rfl,valid rule h last,(Block.length _).trans (congrArg (3+·) price),run⟩

theorem ceiling (hit : a ∈ menu s r) :
    (fee r a).1 ≤ (selectBlock true r.task.source).bytes.length := by
  cases a with
  | plain => exact Nat.le_refl _
  | compressed x =>
    rw [fee,Block.length]
    exact Nat.add_le_add_left (Nat.le_of_lt (contains.mp hit).2) _

def Available (r : Query) (domain : Domain) (p : Price) :=
  (∃ b, Plain b r.task.source ∧ b.Valid 131072 ∧ b.bytes.length = p.1 ∧
    ∃ us, Schedule [Direct.mode r.task.width] (Direct.Immediate.ops r.task.source) us ∧ us.length = p.2) ∨
  (∃ q, Physical r domain q ∧ q.1 ≤ 131072 ∧ p = (3+q.1,q.2))

def options (s : Solver) (r : Query) := Project.prune (fee r) (menu s r)

variable {domain : Domain} {q : Price}

theorem valid (sound : Sound domain Group.limits [] r.task.source)
    (ok : Answer r.engine domain r.task.width r.task.work.cap (s.fine r))
    (wide : 0 < r.task.width) (small : r.task.source.length ≤ 131072) (hit : a ∈ menu s r) :
    Available r domain (fee r a) := by
  cases a with
  | plain =>
    have ⟨legal,num,_⟩ := Direct.Immediate.optimal wide r.task.source
    exact .inl ⟨_,select_plain true r.task.source,select_valid _ small,rfl,_,legal,num⟩
  | compressed x =>
    have row := ok.valid x (Search.selected (contains.mp hit).1)
    exact .inr ⟨_,allowed row sound small,fits small hit,rfl⟩

theorem plain_low (sound : Sound domain Group.limits [] r.task.source)
    (physical : Physical r domain q) : Direct.Immediate.issues r.task.width r.task.source ≤ q.2 := by
  obtain ⟨_,legal,_,_,_,_,_,prog,tasks,ok,len⟩ := physical
  rw [← len]
  exact Direct.Immediate.cheapest ok (Wave.size (prog.read (sound _ legal)))

theorem below (sound : Sound domain Group.limits [] r.task.source)
    (ok : Answer r.engine domain r.task.width r.task.work.cap (s.fine r))
    (small : r.task.source.length ≤ 131072) (p : Price) (possible : Available r domain p) :
    ∃ a ∈ menu s r, Under (fee r a) p := by
  rcases possible with ⟨b,raw,_,bytes,us,legal,n⟩|⟨q,valid,_,rfl⟩
  · refine ⟨.plain,List.mem_cons_self,?_,?_⟩
    · exact Nat.le_trans (select_min raw true) (Nat.le_of_eq bytes)
    · exact Nat.le_trans (Direct.lower legal) (Nat.le_of_eq n)
  · by_cases keep : q.1 < (selectBlock true r.task.source).payload.length
    · obtain ⟨x,hit,a,b⟩ := Project.covers Search.view (Search.covers sound small ok) valid
      exact ⟨.compressed x,contains.mpr ⟨hit,Nat.lt_of_le_of_lt a keep⟩,
        Nat.add_le_add_left a _,b⟩
    · exact ⟨.plain,List.mem_cons_self,by rw [fee,Block.length];dsimp;omega,
        plain_low (q := q) sound valid⟩

theorem frontier (sound : Sound domain Group.limits [] r.task.source)
    (ok : Answer r.engine domain r.task.width r.task.work.cap (s.fine r))
    (wide : 0 < r.task.width) (small : r.task.source.length ≤ 131072) :
    q ∈ (options s r).map (fee r) ↔ Project.Minimal (Available r domain) q :=
  Project.exact _ (fun _ h => valid sound ok wide small h) (below sound ok small)

theorem admitted (hit : a ∈ options s r) : a ∈ menu s r :=
  ((Project.order (fee r)).basic _).valid _ hit

theorem escape (s : Solver) (r : Query) :
    ∃ a ∈ options s r, Under (fee r a) (fee r .plain) :=
  ((Project.order (fee r)).basic (menu s r)).covers .plain List.mem_cons_self

end RCompress.Zstd.Backward.Search.Wire
