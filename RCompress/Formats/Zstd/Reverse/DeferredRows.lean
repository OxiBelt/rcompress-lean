import RCompress.Formats.Zstd.Reverse.DeferredProjection
import RCompress.Formats.Zstd.Reverse.DeferredMinimum
import RCompress.Formats.Zstd.Joint.ResidualSpace
import RCompress.Algorithms.Waves.SearchSpace

namespace RCompress.Zstd.Backward.Deferred.Catalog
open LZ Wave Wave.Joint RCompress.Zstd.Joined.Stored

def positions (u : Bool) (i n cap : Nat) :=
  (Joint.cross (Compact.labels u i n) (all (LZ.through cap))).map fun z =>
    Deferred.State.mk z.1 z.2.book

def limit (u : Bool) (i n w cap : Nat) :=
  Compact.countKeys u i n * count cap * ((n+1)*w)

variable {q : Search.Query} {i : Nat} {x : Joint.Row Deferred.State Unit}

theorem inside (pos : i ≤ q.task.source.length) (hit : Live q i x) :
    x.code.state ∈ positions (Wave.Alphabet.single q.task.source) i
      (q.task.source.length-i) q.task.work.cap := by
  have path : q.task.work.candidates.Route i x.tokens := (HistoryGraph.route.mp hit.1).1
  have src := Joint.sound q.task.work.candidates _ _ path
  have len : q.task.work.candidates.input.size = q.task.source.length := by
    simp [Joint.Work.candidates,Graph.indexed,Joint.Work.input,Joined.Request.work]
  have fit : (LZ.remaining q.task.work.candidates.input i).length ≤ q.task.source.length := by
    rw [remaining_length,len];omega
  let u := Wave.Alphabet.single q.task.source
  have posEq := (Compact.account_for u src fit).1
  rw [remaining_length,len,Nat.sub_sub_self pos] at posEq
  have key := Compact.includes u i src.progress
  rw [remaining_length,len] at key
  obtain ⟨legal,room,eq⟩ := Live.fields hit
  have second := Catalog.exact.mpr ⟨legal,room⟩
  have base : x.code.state.base = Compact.atRow u i x.tokens := by
    rw [(machine q).unique.mp hit.2.2.1,machine,shape]
    exact posEq
  refine List.mem_map.mpr ⟨_,Joint.member key second,?_⟩
  change Deferred.State.mk _ _ = _
  rw [eq,← base]

theorem rows (pos : i ≤ q.task.source.length) (wide : 0 < q.task.width)
    {xs : List (Joint.Row Deferred.State Unit)}
    (ok : (Joint.Row.order Deferred.State Unit).Frontier (Live q i) xs) :
    xs.length ≤ limit (Wave.Alphabet.single q.task.source) i
      (q.task.source.length-i) q.task.width q.task.work.cap := by
  have le := Joint.profiles (states := positions (Wave.Alphabet.single q.task.source) i
    (q.task.source.length-i) q.task.work.cap) ok wide
      (fun _ hit => inside pos (ok.valid _ hit))
  have size : q.task.work.restricted.input.size = q.task.source.length := by
    simpa [Joined.Request.work] using q.task.work.remaining
  rw [positions,List.length_map,Joint.cross_size,Compact.capacity,Compact.computed,entries,size] at le
  exact le

end RCompress.Zstd.Backward.Deferred.Catalog
