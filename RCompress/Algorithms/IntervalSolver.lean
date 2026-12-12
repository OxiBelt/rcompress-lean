import RCompress.Algorithms.Rising

namespace RCompress.LZ.Bellman

/-- Split a match price so the distance term can be hoisted outside
    the loop over lengths. -/
structure Separate (limits : Limits) (p : Price) where
  lengthCost : Nat → Nat
  distanceCost : Nat → Nat
  agrees : ∀ d n, 0 < d → Range limits d n → lengthCost n + distanceCost d = p (.copy d n)

def takeBest (score : Token → Nat) (best : Node) (t : Token) : Node :=
  let v := score t
  if v < best.score then ⟨v,t⟩ else best

def initialNode (score : Token → Nat) (first : Token) : Node := ⟨score first,first⟩

def Minimized (score : Token → Nat) (xs : List Token) (best : Node) :=
  best.first ∈ xs ∧ best.score = score best.first ∧ ∀ t ∈ xs, best.score ≤ score t

theorem Minimized.step {score : Token → Nat} {xs : List Token} {best : Node}
    (ok : Minimized score xs best) (t : Token) :
    Minimized score (xs ++ [t]) (takeBest score best t) := by
  obtain ⟨member,eq,lower⟩ := ok
  rw [takeBest]
  split
  next gain =>
    refine ⟨by simp,rfl,?_⟩
    intro v mem
    rcases List.mem_append.mp mem with first | last
    · exact Nat.le_trans (Nat.le_of_lt gain) (lower v first)
    · rw [List.mem_singleton.mp last]
      exact Nat.le_refl _
  next tie =>
    refine ⟨List.mem_append.mpr (.inl member),eq,?_⟩
    intro v mem
    rcases List.mem_append.mp mem with first | last
    · exact lower v first
    · rw [List.mem_singleton.mp last];omega

theorem choose_min (score : Token → Nat) (first : Token) (xs : List Token) :
    Minimized score (first::xs) (xs.foldl (takeBest score) (initialNode score first)) := by
  have aux (seen : List Token) (best : Node) (ok : Minimized score seen best)
      (more : List Token) :
      Minimized score (seen ++ more) (more.foldl (takeBest score) best) := by
    induction more generalizing seen best with
    | nil => simpa using ok
    | cons t ts ih =>
      have h := ih _ _ (ok.step t)
      rwa [List.append_assoc,List.singleton_append] at h
  exact aux [first] _ ⟨List.mem_singleton_self _,rfl,by simp [initialNode]⟩ xs

def scanCosts (lengthCost : Nat → Nat) (dist : Nat) (suffix : Values) (i d lo : Nat)
    (best : Node) : Nat → Node
  | 0 => best
  | k+1 =>
    let total := lengthCost lo + dist + suffix (i+lo)
    let next := if total < best.score then Node.mk total (.copy d lo) else best
    scanCosts lengthCost dist suffix i d (lo+1) next k

variable {g : Graph} {p : Price} {i : Nat}

theorem scan_eq (splitCost : Separate g.limits p) (vals : Values)
    (d lo : Nat) (best : Node) (n : Nat)
    (legal : ∀ k, lo ≤ k → k < lo+n → g.Allowed i (.copy d k)) :
    scanCosts splitCost.lengthCost (splitCost.distanceCost d) vals i d lo best n =
      ((List.range' lo n).map (Token.copy d)).foldl (takeBest (offer p vals i)) best := by
  induction n generalizing lo best with
  | zero => rfl
  | succ n ih =>
    rw [scanCosts,List.range'_succ,List.map_cons,List.foldl_cons]
    have step := (legal lo (Nat.le_refl _) (by omega)).1
    obtain ⟨range,pos,_⟩ := edge_copy.mp step
    have fee := splitCost.agrees d lo pos range
    simp only [fee]
    exact ih (lo+1) _ (fun k low high => legal k (by omega) (by omega))

def relax (splitCost : Separate g.limits p) (vals : Values) (i : Nat) (best : Node) (s : Span) :=
  scanCosts splitCost.lengthCost (splitCost.distanceCost s.distance) vals i s.distance s.lo best
    (s.hi+1-s.lo)

theorem relax_eq (cost : Separate g.limits p) (vals : Values) {s : Span} (mem : s ∈ g.thin i)
    (best : Node) :
    relax (g := g) cost vals i best s = s.tokens.foldl (takeBest (offer p vals i)) best := by
  exact scan_eq cost vals _ _ _ _ (fun k lo hi => Graph.thin_valid mem lo (by omega))

theorem fold_eq (cost : Separate g.limits p) (vals : Values) (ss : List Span)
    (contained : ss ⊆ g.thin i) (best : Node) :
    ss.foldl (relax (g := g) cost vals i) best =
      (ss.flatMap Span.tokens).foldl (takeBest (offer p vals i)) best := by
  induction ss generalizing best with
  | nil => rfl
  | cons s ss ih =>
    rw [List.foldl_cons,relax_eq _ _ (contained List.mem_cons_self),
      ih (fun _ h => contained (List.mem_cons_of_mem _ h)),
      List.flatMap_cons,List.foldl_append]

def options (g : Graph) (i : Nat) :=
  g.seed i :: (g.thin i).flatMap Span.tokens

theorem options_valid {t : Token} (here : i < g.input.size) (ok : t ∈ options g i) :
    g.Allowed i t := by
  rcases List.mem_cons.mp ok with eq | mem
  · rw [eq]; exact Graph.seed_ok here
  obtain ⟨s,range,hit⟩ := List.mem_flatMap.mp mem
  cases t with
  | lit => exact False.elim (Span.no_literal hit)
  | copy =>
    obtain ⟨rfl,lo,hi⟩ := Span.mem.mp hit
    exact Graph.thin_valid range lo hi

theorem options_cover (sorted : g.Ordered) (ordered : OrderedPrice g.limits p)
    (vals : Values) (t : Token) (ok : g.Allowed i t) :
    ∃ u ∈ options g i, offer p vals i u ≤ offer p vals i t := by
  cases t with
  | lit x =>
    have eq : g.seed i = .lit x := by rw [Graph.seed,literal.mp ok.1];rfl
    exact ⟨_,List.mem_cons_self,by rw [eq];exact Nat.le_refl _⟩
  | copy d n =>
    obtain ⟨s,mem,near,lo,hi⟩ := Graph.thin_cover sorted ok
    have allowed := Graph.thin_valid mem lo hi
    have pos := (edge_copy.mp allowed.1).2.1
    have price := ordered _ _ _ pos near (edge_copy.mp ok.1).1
    exact ⟨_,List.mem_cons_of_mem _ (List.mem_flatMap.mpr
      ⟨_,mem,Span.mem.mpr ⟨rfl,lo,hi⟩⟩),Nat.add_le_add_right price _⟩

theorem local_of_options (sorted : g.Ordered) (ordered : OrderedPrice g.limits p)
    (vals : Values) (live : i < g.input.size) {v : Node}
    (h : Minimized (offer p vals i) (options g i) v) : Local g p vals i v := by
  refine ⟨options_valid live h.1,h.2.1,?_⟩
  intro t ht
  obtain ⟨u,mem,le⟩ := options_cover sorted ordered vals t ht
  exact Nat.le_trans (h.2.2 _ mem) le

def intervals (g : Graph) (p : Price) (sorted : g.Ordered) (ordered : OrderedPrice g.limits p)
    (cost : Separate g.limits p) : Solver g p where
  choose vals i :=
    let seed := initialNode (offer p vals i) (g.seed i)
    (g.spans i).foldl (relax (g := g) cost vals i) seed
  optimal := by
    intro vals i live
    apply local_of_options sorted ordered vals live
    rw [Graph.spans_eq sorted,fold_eq cost vals _ (fun _ mem => mem)]
    exact choose_min ..

end RCompress.LZ.Bellman
