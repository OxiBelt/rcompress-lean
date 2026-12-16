import RCompress.Formats.Zstd.Reverse.MergeCharge
import RCompress.Formats.Zstd.Reverse.MergeProgram
import RCompress.Formats.Zstd.Reverse.AfterSelection

namespace RCompress.Zstd.Backward.Fuse
open LZ Wave Wave.Joint Anchor

def Closed (routes : Domain) := ∀ ts, routes ts → routes (fold ts)

def Supported (r : Search.Query) (routes : Domain) (ts : List Token) (p : Price) :=
  routes ts ∧ ∃ vs t, Realizes r.start (asks 0 ts) vs t ∧
    (Search.serialize ts vs).length = p.1 ∧ Post.Scheduled r.task ts p.2

def DirectPrice (r : Search.Query) (routes : Domain) (p : Price) :=
  ∃ ts, routes ts ∧ normal ts ∧ Anchor.quote r.start ts = p.1 ∧
    Post.Scheduled r.task ts p.2

variable {r : Search.Query} {routes : Domain} {p : Price} {ts : List Token}

theorem complete (r : Search.Query) (small : r.task.source.length ≤ 131072) :
    Closed r.task.work.domain := fun _ h => equivalent h small

theorem actual (source : Sound routes Group.limits [] r.task.source)
    (small : r.task.source.length ≤ 131072) (diff : r.start.first ≠ r.start.second)
    (price : DirectPrice r routes p) : Search.Physical r routes p := by
  obtain ⟨xs,inside,neat,len,plan⟩ := price
  obtain ⟨live,eq⟩ := Anchor.emits diff (source _ inside) small neat
  exact ⟨_,inside,_,_,live,eq.trans len,plan⟩

theorem lower (source : Sound routes Group.limits [] r.task.source)
    (closed : Closed routes) (small : r.task.source.length ≤ 131072)
    (price : Supported r routes ts p) :
    let q := (Anchor.quote r.start (fold ts),p.2)
    DirectPrice r routes q ∧ Under q p ∧ (¬normal ts → q.1 < p.1) := by
  obtain ⟨inside,vs,t,live,len,_,prog,ys,run,tasks⟩ := price
  have legal := source _ inside
  have bound := Nat.le_trans ((related ts).priced legal small r.start)
    (Nat.le_trans (Anchor.interval legal live small).1 (Nat.le_of_eq len))
  refine ⟨⟨_,closed ts inside,done ts,rfl,_,(related ts).program prog,ys,run,tasks⟩,
    ⟨?_,Nat.le_refl _⟩,?_⟩
  · exact Nat.le_trans (Nat.le_add_right _ _) bound
  · intro bad
    have h := strict bad
    unfold saving drop at bound
    dsimp only
    omega

theorem excludes (source : Sound routes Group.limits [] r.task.source)
    (closed : Closed routes) (small : r.task.source.length ≤ 131072)
    (diff : r.start.first ≠ r.start.second) (price : Supported r routes ts p)
    (best : Project.Minimal (Search.Physical r routes) p) : normal ts := by
  obtain ⟨real,le,improve⟩ := lower source closed small price
  have eq := best.2 _ (actual source small diff real) le
  by_cases h : normal ts
  · exact h
  · exact False.elim (Nat.ne_of_lt (improve h) (congrArg Prod.fst eq))

theorem frontier (source : Sound routes Group.limits [] r.task.source)
    (closed : Closed routes) (small : r.task.source.length ≤ 131072)
    (diff : r.start.first ≠ r.start.second) :
    Project.Minimal (Search.Physical r routes) p ↔ Project.Minimal (DirectPrice r routes) p := by
  apply Floor.same (actual source small diff)
  rintro q ⟨xs,price⟩
  obtain ⟨ok,le,_⟩ := lower (r := r) (p := q) (ts := xs) source closed small price
  exact ⟨_,ok,le⟩

end RCompress.Zstd.Backward.Fuse
