import RCompress.Formats.Deflate.Learned.SkylineRefreshCost

namespace RCompress.Deflate.Learned.Skyline.Schedule
open LZ Wave Wave.Joint

def lazyEdges (b : Model) (r : Request) (m : Method) (i : Nat) :=
  let top := JointFixed.Sweep.top r i
  let q := JointFixed.Calendar.build top (JointFixed.Sweep.spans r i)
  literals b r i ++ (lazyRun b.books r.width top q m (top-2)).tokens

theorem same_edges (b : Model) (r : Request) (m : Method) :
    lazyEdges b r m = edges b r m := by
  funext i
  simp only [lazyEdges,edges,copies]
  exact congrArg (literals b r i ++ ·) (consistent ..).2.2

def lazyPicker (b : Model) (r : Request) (m : Method)
    (wide : 0 < r.width) (sat : 2*r.width-2 ≤ r.work.cap) :
    Gate.Picker (b.tariff r) b.enabled r.work.restricted r.width r.work.cap where
  edges := lazyEdges b r m
  valid i t hit := valid wide (by rwa [same_edges] at hit)
  covers i t legal fit on := by
    rw [same_edges]
    exact cover wide sat legal fit on

def cached (b : Model) (r : Request) (m : Method) :=
  if h : 0 < r.width ∧ 2*r.width-2 ≤ r.work.cap then
    Gate.run r.work (lazyPicker b r m h.1 h.2)
  else sparse b r

theorem paired (b : Model) (r : Request) (m : Method) : cached b r m = solve b r m := by
  unfold cached solve
  split
  · simp only [lazyPicker,picker,same_edges]
  · rfl

theorem scalar (b : Model) (r : Request) (m : Method) :
    cached b r m = solve b r .scalar := (paired ..).trans (agreement ..)

theorem result (b : Model) {r : Request} (wide : 0 < r.width) (m : Method) :
    Final b r r.work.routes (cached b r m) := by
  rw [paired];exact certified b wide m

theorem sizes (b : Model) (r : Request) (m : Method) (i : Nat) :
    (lazyEdges b r m i).length ≤ 1+256*slots r.width := by
  rw [lazyEdges,List.length_append]
  refine Nat.add_le_add ?_ (limits b r i m).2.2
  apply Nat.le_trans (List.length_filter_le ..)
  rw [Spans.literals,List.length_map]
  cases r.work.restricted.input[i]? <;> simp

end RCompress.Deflate.Learned.Skyline.Schedule
