import RCompress.Formats.Brotli.FactorWriter

namespace RCompress.Brotli.Run.Aux.Factor

/-- Count each attempted width at each capacity, including failures.
    Count table overlays separately from candidate transitions. -/
inductive Job where
  | ordinary
  | cached
  | forced
  | merge
  deriving DecidableEq, BEq, Repr

def Job.widths : Job → Nat
  | .ordinary | .cached => 6
  | .forced => 1
  | .merge => 0

def Job.fees : Job → Nat
  | .ordinary => 6
  | .forced => 1
  | .cached | .merge => 0

def rightJobs := (clOrder.drop 9).map (fun _ => Job.ordinary) ++ [.forced,.ordinary]
def middleJobs : List Job := [.forced,.cached,.ordinary,.merge]
def leftJobs := (clOrder.take 4).map (fun _ => Job.ordinary)

def phased :=
  rightJobs ++ ((List.range 6).flatMap (fun _ => middleJobs)) ++ leftJobs

def transitions (jobs : List Job) := (jobs.map Job.widths).sum * 33
def overlays (jobs : List Job) := jobs.count .merge * 33

def attempts := 6 * transitions phased
def joins := 6 * overlays phased
def prices := 6 * ((phased.map Job.fees).sum + 6)
def openings := 6 * skips.sum

theorem dimensions :
    transitions rightJobs = 2013 ∧ transitions middleJobs = 429 ∧
    transitions leftJobs = 792 ∧ attempts = 32274 ∧ joins = 1188 ∧
    prices = 798 ∧ openings = 30 := by decide +kernel

theorem phases (x y z : List Job) :
    transitions (x++y++z) = transitions x + transitions y + transitions z := by
  simp [transitions,Nat.add_mul,Nat.add_assoc]

/-- Exact break-even in the affine model, allowing distinct prices
    for transitions, group prices and the extra option reductions. -/
def rawCharge (probe fee : Nat) :=
  branches*probe + (grids.length*(clOrder.length*6 + skips.sum))*fee

def sharedCharge (probe fee overlay : Nat) :=
  attempts*probe + (prices+openings)*fee + joins*overlay

theorem saving (probe fee overlay : Nat) :
    sharedCharge probe fee overlay < rawCharge probe fee ↔
    1188*overlay < 96030*probe + 3240*fee := by
  have base : grids.length*(clOrder.length*6 + skips.sum) = 4068 := by decide +kernel
  obtain ⟨_,_,_,steps,mergedCount,lookups,start⟩ := dimensions
  rw [sharedCharge,rawCharge,base,steps,mergedCount,lookups,start,shape.1]
  omega

theorem menu_bound (bs : List Piece) : (menu bs).length ≤ 36 := by
  have each (a : Nat) : (frontier bs a).length ≤ 3 := List.length_filterMap_le ..
  have many (gs : List Nat) : (gs.flatMap (frontier bs)).length ≤ 3*gs.length := by
    induction gs with
    | nil => simp
    | cons a gs ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons];have := each a;omega
  have more := many (List.range 6)
  rw [List.length_range] at more
  have few : (singletons bs).length ≤ 18 := List.length_filterMap_le ..
  rw [menu,regulars,List.length_append]
  omega

end RCompress.Brotli.Run.Aux.Factor
