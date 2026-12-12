import RCompress.Algorithms.HashGreedy
import RCompress.Algorithms.OffsetWire

namespace RCompress.LZ

/-- Extending the old end of history leaves all relative references intact. -/
theorem Copy.older {h xs : Bytes} {d : Nat} (valid : Copy h d xs) (older : Bytes) :
    Copy (older ++ h) d xs := by
  obtain ⟨pos,avail,eq⟩ := valid
  refine ⟨pos,by rw [List.length_append];omega,?_⟩
  intro k live
  rw [eq k live,List.append_assoc,List.length_append,
    List.getElem?_append_right (show older.length ≤ older.length+h.length-d+k by omega),show older.length+h.length-d+k-older.length =
      h.length-d+k by omega]

theorem Expands.older {p : Limits} {h xs : Bytes} {ts : List Token}
    (valid : Expands p h ts xs) (older : Bytes) :
    Expands p (older ++ h) ts xs := by
  induction valid with
  | nil => exact .nil _
  | @cons h t ts first rest ok _ ih =>
    rw [← List.append_assoc] at ih
    refine .cons ?_ ih
    cases t with
    | lit => exact ok
    | copy => exact ⟨ok.1,ok.2.1,ok.2.2.older older⟩

end RCompress.LZ

namespace RCompress.Zstd.Group
open LZ

def limits : Limits := ⟨131071,3,131072⟩
def ctx (rule : WindowRule) : Context := ⟨131072,[],rule⟩

def pool (ts : List Token) := ts.filterMap fun
  | .lit b => some b
  | .copy .. => none

/-- The literal count is carried until a copy consumes it.
    The final literal residue is implicit. -/
def groups (n : Nat) : List Token → List Sequence
  | [] => []
  | .lit _ :: ts => groups (n+1) ts
  | .copy d k :: ts => ⟨n,d+3,k⟩ :: groups 0 ts

def endpoint (r : Repeats) : List Sequence → Repeats
  | [] => r
  | q :: qs => endpoint ⟨q.offset-3,r.first,r.second⟩ qs

theorem allowed (rule : WindowRule) {written d : Nat} (there : d ≤ written)
    (small : d ≤ limits.window) : (ctx rule).allowed written d := by
  change d ≤ 131071 at small
  cases rule <;> simp [ctx,Context.allowed,there] <;> omega

variable {r : Repeats} {h xs a : Bytes} {ts : List Token}

theorem gather (rule : WindowRule) (r : Repeats)
    (valid : Expands limits (h ++ a) ts xs) (le : a.length + xs.length ≤ 131072) :
    Executes (ctx rule) r h (a ++ pool ts) (groups a.length ts) (a ++ xs)
      (endpoint r (groups a.length ts)) := by
  induction ts generalizing r h a xs with
  | nil =>
    have := expands_nil.mp valid
    subst xs
    simp only [pool,groups,endpoint,List.filterMap_nil,List.append_nil]
    exact .last ..
  | cons t ts ih =>
    obtain ⟨first,rest,head,tail,rfl⟩ := expands_cons.mp valid
    rw [List.length_append] at le
    cases t with
    | lit b =>
      have eq : first = [b] := head
      subst first
      simp only [List.length_cons,List.length_nil] at le
      rw [List.append_assoc] at tail
      have step := ih r (a := a ++ [b]) tail (by simp;omega)
      simpa [groups,pool] using step
    | copy d k =>
      obtain ⟨range,len,copy⟩ := head
      obtain ⟨dist,_,low,high⟩ := range
      change 3 ≤ k at low
      change k ≤ 131072 at high
      let s : Repeats := ⟨d,r.first,r.second⟩
      have pos := copy.1
      have transition : Transition r a.length (d+3) s := .inl ⟨by omega,rfl⟩
      have window := allowed rule (written := h.length+a.length)
        (by simpa using copy.2.1) dist
      have next := ih s (h := h ++ a ++ first) (a := []) (by simpa using tail) (by simp;omega)
      have size : sized ⟨a.length,d+3,k⟩ := by simp [sized,low];omega
      have spec := Executes.next size rfl transition window len
        (by simpa [s,ctx] using copy : Copy ((ctx rule).dictionary ++ h ++ a) s.first first)
        next
      simpa [pool,groups,endpoint,s] using spec

/-- Every block-local parser can feed the same proof and wire encoder. -/
structure Source where
  tokens : Bytes → List Token
  valid : ∀ x, Expands limits [] (tokens x) x

def greedy (slots depth : Nat) : Source :=
  ⟨Graph.encode limits slots depth [],Graph.encode_spec limits slots depth []⟩

def literals (src : Source) (xs : Bytes) := pool (src.tokens xs)
def sequences (src : Source) (xs : Bytes) := groups 0 (src.tokens xs)

theorem projected (src : Source) (rule : WindowRule) (r : Repeats) (h : Bytes)
    (small : xs.length ≤ 131072) :
    Executes (ctx rule) r h (literals src xs) (sequences src xs) xs
      (endpoint r (sequences src xs)) := by
  have run := (src.valid xs).older h
  have sem := gather rule r (a := []) run (by simpa)
  simpa [sequences,literals] using sem

theorem count {c : Context} {qs : List Sequence} {s : Repeats}
    (run : Executes c r h a qs xs s) :
    a.length + 3*qs.length ≤ xs.length := by
  induction run with
  | last => simp
  | next size _ _ _ n _ _ ih =>
    have := size.2.1
    simp only [List.length_append,List.length_cons]
    omega

theorem charges (src : Source) (small : xs.length ≤ 131072) :
    (src.tokens xs).length ≤ xs.length ∧ (literals src xs).length +
      3*(sequences src xs).length ≤ xs.length ∧ (sequences src xs).length ≤ 43690 := by
  have le := count (projected src .rfc initial [] small)
  exact ⟨(src.valid xs).progress,le,by omega⟩

end RCompress.Zstd.Group
