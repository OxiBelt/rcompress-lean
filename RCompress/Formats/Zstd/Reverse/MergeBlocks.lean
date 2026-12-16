import RCompress.Formats.Zstd.Reverse.MergePlanner

namespace RCompress.Zstd.Backward.Fuse.Wire
open LZ Wave Wave.Joint

abbrev Action := Option (List Token)

def cost (q : Search.Query) : Action → Price
  | none => Search.Wire.fee q .plain
  | some ts => (3+(Fuse.fee q ts).1,(Fuse.fee q ts).2)

def block (q : Search.Query) (old : Tracks) (last : Bool) : Action → Block × Tracks
  | none => Search.Wire.emit q old last .plain
  | some ts =>
    let o := Fuse.offer {old with repeats := q.start} ts
    (o.block last,o.next)

def replay (q : Search.Query) : Action → Option Bytes
  | none => Search.Wire.direct q .plain
  | some ts => Fuse.direct q ts

def choices (e : Planner) (q : Search.Query) : List Action :=
  none :: ((e.plans q).filter
    (fun ts => (Fuse.fee q ts).1 < (selectBlock true q.task.source).payload.length)).map some

def options (e : Planner) (q : Search.Query) := Project.prune (cost q) (choices e q)

variable {e : Planner} {q : Search.Query} {a : Action} {ts : List Token} {p : Price}

theorem coded :
    some ts ∈ choices e q ↔ ts ∈ e.plans q ∧
      (Fuse.fee q ts).1 < (selectBlock true q.task.source).payload.length := by
  simp [choices]

theorem admitted (hit : a ∈ options e q) : a ∈ choices e q :=
  ((Project.order _).basic _).valid _ hit

theorem ceiling (hit : a ∈ choices e q) :
    (cost q a).1 ≤ (selectBlock true q.task.source).bytes.length := by
  cases a with
  | none => exact Nat.le_refl _
  | some ts =>
    rw [cost,Block.length]
    exact Nat.add_le_add_left (Nat.le_of_lt (coded.mp hit).2) _

theorem fits (h : ReadyQuery q) (ok : some ts ∈ choices e q) : (Fuse.fee q ts).1 ≤ 131072 := by
  have top := Nat.le_trans (ceiling ok) (select_no_larger true q.task.source)
  have small := h.small
  rw [cost] at top
  dsimp only at top
  omega

theorem available (h : ReadyQuery q) (hit : a ∈ choices e q) :
    Search.Wire.Available q q.task.work.routes (cost q a) := by
  cases a with
  | none =>
    have ⟨ok,n,_⟩ := Direct.Immediate.optimal h.wide q.task.source
    exact .inl ⟨_,select_plain true _,select_valid _ h.small,rfl,_,ok,n⟩
  | some ts =>
    have legal := (e.exact h).mp (List.mem_map.mpr ⟨ts,(coded.mp hit).1,rfl⟩)
    exact .inr ⟨_,legal.1,fits h hit,rfl⟩

theorem below (e : Planner) (h : ReadyQuery q) (p : Price)
    (possible : Search.Wire.Available q q.task.work.routes p) :
    ∃ a ∈ choices e q, Under (cost q a) p := by
  rcases possible with ⟨_,ok,_,len,_,run,n⟩|⟨z,valid,_,rfl⟩
  · exact ⟨none,List.mem_cons_self,Nat.le_trans (select_min ok true) (Nat.le_of_eq len),
      Nat.le_trans (Direct.lower run) (Nat.le_of_eq n)⟩
  · by_cases keep : z.1 < (selectBlock true q.task.source).payload.length
    · obtain ⟨ts,hit,le,low⟩ := e.covers h _ valid
      exact ⟨some ts,coded.mpr ⟨hit,Nat.lt_of_le_of_lt le keep⟩,Nat.add_le_add_left le _,low⟩
    · exact ⟨none,List.mem_cons_self,by rw [cost,Search.Wire.fee,Block.length];dsimp;omega,
        Search.Wire.plain_low (q := z) q.task.work.sound valid⟩

theorem frontier (h : ReadyQuery q) :
    p ∈ (options e q).map (cost q) ↔
      Project.Minimal (Search.Wire.Available q q.task.work.routes) p :=
  Project.exact _ (fun _ hit => available h hit) (below e h)

theorem equal (h : ReadyQuery q) (s : Search.Solver) :
    p ∈ (options e q).map (cost q) ↔ p ∈ (Search.Wire.options s q).map (Search.Wire.fee q) :=
  (frontier h).trans (Search.Wire.frontier q.task.work.sound
    (s.answer h.wide h.small) h.wide h.small).symm

end RCompress.Zstd.Backward.Fuse.Wire
