import RCompress.Formats.Shared.Search.RankDriven

namespace RCompress.Shared.Search
open Brotli Brotli.Scalars

inductive Side where
  | words
  | transforms
  deriving DecidableEq, BEq, Repr

abbrev Policy := Nat → Job → Side

def fewer : Policy := fun w j => if w ≤ j.rows.length then .words else .transforms

inductive Plan where
  | words (bank : Bank) (family : Family) (post : Post)
  | transforms (size : Nat) (tab : WordTable) (family : Family) (rows : List Row)

def Plan.run : Plan → Bytes → Option Nat
  | .words b f t => byWord b f t
  | .transforms n tab f rs => byRank n tab f rs

def arrange (side : Side) (b : Bank) (j : Job) : Plan :=
  match side with
  | .words => .words b j.shape.family (ranks j.rows)
  | .transforms => .transforms b.size (b.compile j.shape.family) j.shape.family j.rows

theorem arrangeSpec (side : Side) (b : Bank) (j : Job) (core : Bytes) :
    Minimum ((arrange side b j).run core) (Produces b j.shape.family j.rows core) := by
  cases side
  · exact wordSpec b _ _ _
  · exact rankSpec b _ _ _

structure Block where
  shape : Class
  plan : Plan

def Block.query (q : Block) (target : Bytes) :=
  (peel q.shape.lead q.shape.trail target).bind q.plan.run

def Job.accepts (j : Job) (b : Bank) (target : Bytes) (id : Nat) :=
  ∃ i, i < b.size ∧ ∃ p r, (p,r) ∈ j.rows ∧
    (j.shape.atParam p).run (b.word i) = target ∧ b.id i r = id

def Job.prepare (j : Job) (b : Bank) (rule : Policy) : Block :=
  ⟨j.shape,arrange (rule b.size j) b j⟩

theorem Job.solved (j : Job) (b : Bank) (rule : Policy) (target : Bytes) :
    Minimum ((j.prepare b rule).query target) (j.accepts b target) := by
  intro k
  simp only [Block.query,prepare,accepts,Class.lookup]
  cases h : peel j.shape.lead j.shape.trail target with
  | none => simp
  | some core =>
    rw [Option.bind_some,arrangeSpec _ _ _ _ k]
    simp only [Produces,Option.some.injEq,eq_comm (a := core)]

def plan (ts : Array Transform) (b : Bank) (rule : Policy) :=
  (jobs ts).map fun j => j.prepare b rule

def search (ps : List Block) (target : Bytes) := reduce ps fun q => q.query target

theorem planSpec (ts : Array Transform) (b : Bank) (rule : Policy) (target : Bytes) :
    Minimum (search (plan ts b rule) target) (fun id => ∃ j ∈ jobs ts, j.accepts b target id) := by
  intro k
  simp only [search,reduce_iff,plan,List.mem_map]
  constructor
  · rintro ⟨_,⟨j,hit,rfl⟩,win⟩
    obtain ⟨i,m,le⟩ := (j.solved b rule target k).mp win
    exact ⟨_,⟨j,hit,m⟩,le⟩
  · rintro ⟨i,⟨j,hit,m⟩,le⟩
    exact ⟨_,⟨_,hit,rfl⟩,(j.solved b rule target k).mpr ⟨i,m,le⟩⟩

end RCompress.Shared.Search
