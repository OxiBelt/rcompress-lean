import RCompress.Formats.Zstd.ScheduleSeeds

namespace RCompress.Zstd.Schedule
open Retention

abbrev Tree := Option Huffman.Book
abbrev Write := Unit → Block
abbrev Item := Payload Write
abbrev Step := Action Tree Write
abbrev Choice := Row Tree Write

/-- The continuation sees only the literal book. Repeat offsets, tables
    and the complete history are quantified over in the simulation. -/
def Matches (s : Tree) (xs : Bytes) (last : Bool) (a : Step) :=
  let blk := a.item.word ()
  blk.Valid 131072 ∧ blk.last = last ∧ blk.bytes.length = a.item.fee ∧
  ∀ rule (old : Tracks) h, old.tree = s → ∃ t,
    Part (Group.ctx rule) old h blk xs t ∧ t.tree = a.state

def coded (last : Bool) (z : Bytes) (o : Literals.Offer) : Item :=
  let n := o.size + z.length
  ⟨3+n,fun _ => ⟨last,2,n,o.data ++ z⟩⟩

def retain (last : Bool) (plain : Block) (pool z : Bytes) (s : Tree) : Item :=
  let o := Literals.carry s pool
  if o.size + z.length < plain.payload.length then coded last z o
  else ⟨3+plain.payload.length,fun _ => plain⟩

def install (last : Bool) (pool z : Bytes) (seed : Seed) : Option Step := do
  let o ← seed.use pool
  if o.size + z.length ≤ 131072 then some ⟨o.next,coded last z o⟩ else none

def row (lib : Library) (src : Group.Source) (last : Bool) (xs : Bytes) : Choice :=
  let ts := src.tokens xs
  let pool := Group.pool ts
  let z := Group.pack (Group.groups 0 ts)
  ⟨retain last (selectBlock last xs) pool z,(lib pool).filterMap (install last pool z)⟩

variable {xs : Bytes} {s : Tree} {src : Group.Source} {last : Bool} {a : Step}

theorem coded_ok {lit : Literals.Offer} (cap : xs.length ≤ 131072)
    (spec : Literals.Section s (Group.literals src xs) lit.next lit.data)
    (price : lit.data.length = lit.size)
    (room : lit.size + (Group.pack (Group.sequences src xs)).length ≤ 131072) :
    Matches s xs last ⟨lit.next,coded last (Group.pack (Group.sequences src xs)) lit⟩ := by
  refine ⟨?_,rfl,?_,?_⟩
  · simp [coded,Block.Valid,Block.extent,blockLimit,price,room]
  · rw [Block.length];simp [coded,price]
  intro rule old h same
  have run := Group.projected src rule old.repeats h cap
  have wire := (Group.section_ok false old.tables run cap).2.2.1
  rw [← same] at spec
  exact ⟨_,.coded rfl rfl spec wire run cap,rfl⟩

theorem held (src : Group.Source) (s : Tree) (last : Bool) (cap : xs.length ≤ 131072) :
    Matches s xs last ⟨s,retain last (selectBlock last xs) (Group.literals src xs)
      (Group.pack (Group.sequences src xs)) s⟩ := by
  have pool : (Group.literals src xs).length ≤ 131072 := by
    have := (Group.charges src cap).2.1;omega
  have ok := Literals.carry_ok pool s
  have plain := select_valid last cap
  rw [retain]
  split
  next small =>
    have room : (selectBlock last xs).payload.length ≤ 131072 := plain.2.2.2
    have goal := coded_ok (last := last) (src := src) cap ok.1 ok.2.1
      (Nat.le_trans (Nat.le_of_lt small) room)
    rw [carry_stable] at goal
    exact goal
  next =>
    exact ⟨plain,select_last ..,Block.length _,fun _ old _ eq =>
      ⟨old,.raw (select_plain last xs) cap,eq⟩⟩

theorem installed {seed : Seed} (cap : xs.length ≤ 131072)
    (hit : install last (Group.literals src xs) (Group.pack (Group.sequences src xs)) seed =
      some a) : Matches s xs last a := by
  obtain ⟨o,used,finish⟩ := Option.bind_eq_some_iff.mp hit
  have pool : (Group.literals src xs).length ≤ 131072 := by
    have := (Group.charges src cap).2.1;omega
  obtain ⟨valid,price⟩ := Seed.valid used pool s
  split at finish
  next room => cases finish;exact coded_ok cap valid price room
  next => contradiction

theorem row_ok {lib : Library} (cap : xs.length ≤ 131072)
    (allowed : a = (row lib src last xs).keep s ∨ a ∈ (row lib src last xs).menu) :
    Matches s xs last a := by
  rcases allowed with rfl|install
  · exact held src s last cap
  · obtain ⟨seed,_,hit⟩ := List.mem_filterMap.mp install
    exact installed (src := src) cap hit

theorem menuBound (lib : Library) (src : Group.Source) (last : Bool) (xs : Bytes) :
    (row lib src last xs).menu.length ≤ (lib (Group.literals src xs)).length :=
  List.length_filterMap_le ..

end RCompress.Zstd.Schedule
