import RCompress.Formats.Zstd.CaptureFrame

namespace RCompress.Zstd.Retarget.Fused
open LZ SplitReplay

def Live (src : Sources) (h : Bytes) (ring : Ring) (v : Total) :=
  ring.Growing src.ceiling h ∧ v.position = h.length ∧ XXH.Valid v.digest h

theorem start (src : Sources) : Live src [] (Ring.create 0) empty :=
  ⟨Ring.blank _,rfl,XXH.seeded []⟩

variable {src : Sources} {ring : Ring} {h : Bytes} {v : Total} {old next : Tracks} {k : Nat}
  {b : Block} {a : Buffer} {n : Need}

theorem next_live (live : Live src h ring v)
    (out : step src old ring v.position k b = some (a,next,n)) :
    Live src (h ++ a.toList) (ring.bulk src.ceiling a) (advance v b a n) ∧
    a.size ≤ min k (blockLimit src.window) := by
  obtain ⟨held,pos,digest⟩ := live
  rw [pos,step_eq held] at out
  obtain ⟨⟨xs,t⟩,head,more⟩ := Option.bind_eq_some_iff.mp out
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp more
  cases done
  obtain ⟨sem,room⟩ := part_iff.mp head
  have cap : xs.length ≤ blockLimit src.window := by
    cases sem with
    | raw _ le | coded _ _ _ _ _ le => exact le
  refine ⟨⟨held.bulk _,by simp [advance,pos],digest.continue_feed _⟩,?_⟩
  rw [List.size_toArray]
  exact Nat.le_min.mpr ⟨room,cap⟩

/-- Logical byte contents. Excludes input, dictionary, literal pool,
    entropy tables and any copies of these data by the runtime. -/
theorem workspace (live : Live src h ring v)
    (out : step src old ring v.position k b = some (a,next,n)) :
    ring.cells.size + a.size + v.digest.tail.length ≤
      min src.window h.length + min k (min src.window 131072) + 31 := by
  have room := (next_live live out).2
  have size := live.1.1.capacity
  have cap := ceiling_bound src
  obtain ⟨_,_,_,lt,_⟩ := live.2.2
  unfold blockLimit at room
  omega

theorem final {p : Policy} {header : Header} {d : Dictionary} {bs : List Block} {t : Total}
    (out : walk (SplitReplay.source p header d) d.tracks (Ring.create 0) k empty bs = some t) :
    t.position ≤ k ∧ t.digest.length = t.position ∧ t.digest.tail.length ≤ 31 ∧
    t.need.Close ∧ t.need.floor p.rule ≤ header.window := by
  rw [run_eq] at out
  obtain ⟨⟨xs,st⟩,ex,more⟩ := Option.bind_eq_some_iff.mp out
  obtain ⟨x,seen,done⟩ := Option.bind_eq_some_iff.mp more
  cases done
  obtain ⟨sem,le⟩ := blocks_exact.mp ex
  obtain ⟨y,analysis,⟨close,fit,_⟩,_⟩ := Projection.chain sem
  rw [List.length_nil,seen,Option.some.injEq] at analysis
  subst y
  have eq := (XXH.seeded xs).choose_spec.2.2.2
  exact ⟨le,eq,XXH.tail_bound _,close,fit.2⟩

end RCompress.Zstd.Retarget.Fused
