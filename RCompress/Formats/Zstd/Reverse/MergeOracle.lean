import RCompress.Formats.Zstd.Reverse.MergeGrammar

namespace RCompress.Zstd.Backward.Fuse
open LZ Wave Wave.Joint

def Good (q : Search.Query) (ts : List Token) :=
  q.task.work.routes ts ∧ Rebase.required ts ≤ q.task.work.cap ∧ Anchor.normal ts

def fee (q : Search.Query) (ts : List Token) : Price :=
  (Anchor.quote q.start ts, Post.cost q.task ts)

def admissible (q : Search.Query) := (Joint.paths q.task.work.restricted 0).filter Anchor.normal

def direct (q : Search.Query) (ts : List Token) :=
  let ops := Shortcut.program q.task.work.cap ts
  perform [Direct.mode q.task.width] [] ops (Direct.plan q.task.width ops)

variable {r : Search.Query} {ts : List Token} {p : Price}

theorem paths : ts ∈ admissible r ↔ Good r ts := by
  rw [admissible,List.mem_filter,Joint.paths_iff,Work.restricted,HistoryGraph.route,Good]
  exact and_assoc

theorem Good.legal (ok : Good r ts) : Expands Group.limits [] ts r.task.source :=
  r.task.work.sound _ ok.1

theorem Good.costed (ok : Good r ts) (wide : 0 < r.task.width) :
    DirectPrice r r.task.work.routes (fee r ts) :=
  ⟨ts,ok.1,ok.2.2,rfl,Post.minimum wide (Post.membership.mpr ⟨ok.legal,ok.2.1⟩)⟩

theorem Good.run (ok : Good r ts) (wide : 0 < r.task.width) :
    direct r ts = some r.task.source := by
  have prog := Rebase.maximal ok.legal ok.2.1
  have good := prog.read ok.legal
  exact (Direct.optimal (Direct.live good wide)).1.execute good

theorem Good.deliver (ok : Good r ts) (small : r.task.source.length ≤ 131072)
    (diff : r.start.first ≠ r.start.second) (old : Tracks) :
    let selected := {old with repeats := r.start}
    let o := offer selected ts
    o.Sound selected r.task.source ∧ o.payload.length = (fee r ts).1 := by
  refine ⟨sound diff ok.legal small,?_⟩
  change (emit r.start ts).length = Anchor.quote r.start ts
  rw [(real diff ok.legal small).2,stable ok.2.2]

theorem dominates (wide : 0 < r.task.width) (price : DirectPrice r r.task.work.routes p) :
    ∃ xs ∈ admissible r, Under (fee r xs) p := by
  obtain ⟨xs,inside,neat,bytes,exec⟩ := price
  have ⟨seen,low⟩ := Post.lower wide (r.task.work.sound _ inside) exec
  exact ⟨xs,paths.mpr ⟨inside,(Post.membership.mp seen).2,neat⟩,Nat.le_of_eq bytes,low⟩

def oracle (q : Search.Query) := Project.prune (fee q) (admissible q)

theorem enumeration (wide : 0 < r.task.width) :
    p ∈ (oracle r).map (fee r) ↔ Project.Minimal (DirectPrice r r.task.work.routes) p :=
  Project.exact _ (fun _ h => (paths.mp h).costed wide) (fun _ => dominates wide)

theorem compare (s : Search.Solver) (wide : 0 < r.task.width)
    (small : r.task.source.length ≤ 131072) (diff : r.start.first ≠ r.start.second) :
    p ∈ (oracle r).map (fee r) ↔ p ∈ (s.solve r).map Search.view :=
  (enumeration wide).trans (restricted small diff wide s).symm

end RCompress.Zstd.Backward.Fuse
