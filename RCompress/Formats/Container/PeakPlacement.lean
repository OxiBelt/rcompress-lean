import RCompress.Formats.Container.PeakComposition
import RCompress.Formats.Container.PlacementPlanner

namespace RCompress.Container.Placement.Joint
open RCompress.Container.Stream.Pressure Trade

def ahead (pos : Nat) (x : Span) := max x.past (1+SelfSize.width pos)
def behind (y : Span) := y.future

def splitPrice (pos : Nat) (x y : Span) := max (ahead pos x) (behind y)

def pastScore (s : Split) := ahead s.pos (tally .stream s.left)
def futureScore (s : Split) := behind (tally .stream s.right)

theorem footer (s : Split) (d : Directory) :
    extra (s.lastRow d).chunk = 1+SelfSize.width s.pos := by
  have one : (Wire.Varint.put 0).length = 1 := by
    rw [Wire.Varint.put,ite_eq_left (by decide)];rfl
  change (10::s.footer.put).length - 1 = _
  rw [List.length_cons,Footer.put,Split.footer,List.length_append,List.length_reverse,
    List.length_reverse]
  simp only [one,SelfSize.width,Nat.add_sub_cancel]

theorem price_eq (p : Profile) {s : Split} {d : Directory}
    (plain : s.Plain) (ok : s.pick = some d) :
    frameBill .stream p (s.file p d) = max (pastScore s) (futureScore s) := by
  rw [Joint.exact _ _ plain ok,price]
  simp only [Reader.pay,footer,
    show extra (s.slot d).chunk = 0 from rfl]
  have h := (valid .stream s.left).1
  unfold pastScore futureScore ahead behind;omega

def replace (x y : Nat) (a : Site) : Site :=
  {a with left := x,right := y,cost := {a.cost with queue := max x y}}

def change (s : Split) := replace (pastScore s) (futureScore s)

def reprice (ps : List Piece) (a : Site) := change (Batch.gap ps a.query) a

theorem pair {a b : Site} (ps : List Piece) (order : OrderedPair a b) :
    OrderedPair (reprice ps a) (reprice ps b) := by
  obtain ⟨lt,pos,_,_,front⟩ := order
  have le := SelfSize.mono (raised (ps := ps) lt).1
  have pre : (Batch.gap ps b.query).left.Sublist (Batch.gap ps a.query).left := by
    rw [previous.1,previous.1]
    exact List.take_sublist_take_left (by omega)
  have post : (Batch.gap ps a.query).right.Sublist (Batch.gap ps b.query).right := by
    rw [previous.2,previous.2]
    exact List.drop_sublist_drop_left _ (by omega)
  have bound := (Joint.monotone .stream pre).1
  refine ⟨lt,pos,?_,(Joint.monotone .stream post).2,front⟩
  change pastScore (Batch.gap ps b.query) ≤ pastScore (Batch.gap ps a.query)
  unfold pastScore ahead
  omega

def oracle (ps : List Piece) := (Trade.live ps).map (reprice ps)

theorem layout (ps : List Piece) : Trade.Layout (oracle ps) := by
  constructor
  · rw [oracle,List.pairwise_map]
    exact (Trade.ordered ps).imp (fun h => pair ps h)
  · intro a mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    rfl

end RCompress.Container.Placement.Joint

namespace RCompress.Container.Placement.Joint
open RCompress.Container.Stream.Pressure Trade

/-- Observe actual byte lengths and the accepted-frame ledger, without
    consulting the directional summaries or any other placement. -/
def observe (p : Profile) (s : Split) : Option Cost := do
  guard s.allowed
  let d ← s.pick
  return ⟨(s.bytes p d).length,frameBill .stream p (s.file p d),
    (Frame.put (p.convention.encode true) (s.front++[.directory d])).length⟩

theorem same {s : Split} (ok : s.Plain) (p : Profile) :
    (Trade.observe p s).map (fun a => (change s a).cost) = observe p s := by
  rw [Trade.observe,observe]
  cases h : s.allowed with
  | false => rfl
  | true =>
    cases k : s.pick with
    | none => rfl
    | some d =>
      have eq := price_eq p ok k
      simp only [guard,↓reduceIte,Bind.bind,Option.bind,Option.pure_def,eq]
      rfl

theorem all_equal (ps : List Piece) :
    Trade.efficient (oracle ps) = Trade.Sweep.frontier (oracle ps) :=
  Trade.fast (layout ps)

end RCompress.Container.Placement.Joint
