import RCompress.Formats.Deflate.JointBytes

namespace RCompress.Deflate.JointFixed
open LZ LZ.Wave Joint

def candidates (r : Request) (m : Method) (budget : Nat) :=
  (blocks r m).filter (fun x => decide (x.price.2 ≤ budget))

def pick (r : Request) (m : Method) (budget : Nat) :=
  (candidates r m budget).minOn? (fun x => (stored x).1)

def compress (r : Request) (m : Method) (budget : Nat) :=
  (pick r m budget).map write

def Fits (r : Request) (budget : Nat) (wire : Bytes) :=
  ∃ ts b k, Physical r wire ts b k ∧ k ≤ budget

variable {r : Request} {budget : Nat} {wire : Bytes} {x : Flat.Entry} {m : Method}

theorem candidate (wide : 0 < r.width) (deep : r.work.Full)
    (possible : Fits r budget wire) (m : Method) :
    ∃ x ∈ candidates r m budget, (stored x).1 ≤ wire.length := by
  obtain ⟨ts,b,k,real,le⟩ := possible
  have price : BytePrice r (wire.length,k) := ⟨_,_,_,real,rfl⟩
  obtain ⟨y,mem,low⟩ := Project.covers stored (below wide deep m) price
  exact ⟨y,List.mem_filter.mpr ⟨mem,decide_eq_true (Nat.le_trans low.2 le)⟩,low.1⟩

theorem chosen (hit : pick r m budget = some x) :
    x ∈ r.solutions m ∧ x.price.2 ≤ budget ∧
      ∀ y ∈ candidates r m budget, (stored x).1 ≤ (stored y).1 := by
  rw [pick] at hit
  by_cases empty : candidates r m budget = []
  · rw [empty] at hit;contradiction
  rw [List.minOn?_eq_some_minOn empty] at hit
  cases hit
  have mem : (candidates r m budget).minOn (fun x => (stored x).1) empty ∈ candidates r m budget :=
    List.minOn_mem
  have ⟨live,low⟩ := List.mem_filter.mp mem
  exact ⟨selected live,of_decide_eq_true low,fun _ h => List.apply_minOn_le_of_mem (f := fun x => (stored x).1) h⟩

theorem minimum (wide : 0 < r.width) (deep : r.work.Full)
    (hit : compress r m budget = some wire) :
    Fits r budget wire ∧ ∀ alt, Fits r budget alt → wire.length ≤ alt.length := by
  obtain ⟨x,yes,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨member,le,best⟩ := chosen yes
  refine ⟨⟨_,_,_,realized wide member,le⟩,?_⟩
  intro alt ok
  obtain ⟨y,found,low⟩ := candidate wide deep ok m
  rw [Request.wire_size wide member]
  exact Nat.le_trans (best y found) low

theorem impossible (wide : 0 < r.width) (deep : r.work.Full) :
    compress r m budget = none ↔ ∀ alt, ¬ Fits r budget alt := by
  constructor
  · intro miss alt yes
    obtain ⟨y,found,_⟩ := candidate wide deep yes m
    have nonempty : candidates r m budget ≠ [] := by intro h;rw [h] at found;contradiction
    rw [compress,pick,List.minOn?_eq_some_minOn nonempty] at miss
    contradiction
  · intro no
    cases hit : compress r m budget with
    | none => rfl
    | some data => exact (no data (minimum wide deep hit).1).elim

theorem decode (wide : 0 < r.width) (hit : compress r m budget = some wire)
    {k : Nat} (enough : r.source.length ≤ k) :
    inflateFixed r.history k wire = some r.source := by
  obtain ⟨_,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  exact Request.fixed wide (chosen found).1 enough

end RCompress.Deflate.JointFixed

namespace RCompress.Deflate.JointFixed
open LZ LZ.Wave Joint

theorem literal_cost (cap : Nat) (v : Bytes) (a : Direct.Carry) {w : Nat} (wide : 0 < w) :
    Direct.Period.fold w cap a (v.map Token.lit) = Direct.jump a w v.length := by
  induction v generalizing a with
  | nil => rw [List.length_nil,Direct.zero];rfl
  | cons x xs ih =>
    rw [List.map_cons,Direct.Period.fold,List.foldl_cons,← Direct.Period.fold,
      ih,List.length_cons,Direct.front _ wide];rfl

theorem floor {r : Request} (wide : 0 < r.width) (budget : Nat) :
    (∃ bytes, Fits r budget bytes) ↔ rounds r.width r.source.length ≤ budget := by
  constructor
  · rintro ⟨bytes,ts,b,k,⟨spelling,ops,prog,tasks,legal,eq⟩,le⟩
    obtain ⟨_,_,_,valid,_⟩ := spelling
    have minimum := tasksMin wide (fun m mem => by
      rw [List.mem_singleton.mp mem];exact Nat.le_refl _) legal
    rw [Wave.size (prog.read valid)]
    exact Nat.le_trans minimum (by omega)
  · intro le
    let ts := r.source.map Token.lit
    have valid : Expands limits r.history ts r.source := literals _ _ _
    have room (v : Bytes) : Rebase.required (v.map Token.lit) ≤ r.work.cap := by
      induction v with
      | nil => exact Nat.zero_le _
      | cons _ _ ih => exact ih
    have prog := Rebase.maximal valid (room _)
    have ⟨legal,len,_⟩ := Direct.optimal (Direct.live (prog.read valid) wide)
    have eq : Direct.Period.cost r.width r.work.cap ts = rounds r.width r.source.length := by
      rw [Direct.Period.cost,literal_cost _ _ _ wide,Direct.price,Direct.start]
      simp
    rw [Direct.Period.result valid wide] at eq
    exact ⟨_,_,_,_,⟨encoded valid,_,prog,_,legal,len.trans eq⟩,le⟩

end RCompress.Deflate.JointFixed

namespace RCompress.Deflate.JointFixed
open LZ

def early (r : Request) (m : Method) (budget : Nat) :=
  if 0 < r.width ∧ r.source.length ≤ budget*r.width then compress r m budget else none

variable {r : Request} {m : Method} {budget : Nat}

theorem misses (wide : 0 < r.width) (deep : r.work.Full) :
    compress r m budget = none ↔ budget*r.width < r.source.length := by
  rw [impossible wide deep]
  have eq := floor wide budget
  rw [rounds_le wide] at eq
  exact ⟨fun no => Nat.lt_of_not_ge fun le =>
    (eq.mpr le).elim fun x h => no x h,
    fun lt x hit => Nat.not_le_of_gt lt (eq.mp ⟨x,hit⟩)⟩

theorem early_eq (wide : 0 < r.width) (deep : r.work.Full) (m : Method) (budget : Nat) :
    early r m budget = compress r m budget := by
  rw [early]
  split
  · rfl
  next h => exact ((misses wide deep).mpr (by omega)).symm

end RCompress.Deflate.JointFixed
