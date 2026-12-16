import RCompress.Formats.Zstd.Joint.GroupSpace

namespace RCompress.Zstd.Joined.Stored.Compact.Layout

def table (w : Nat) := ((List.range (groups w)).map (start w)).toArray

def probe (a : Array Nat) (n k : Nat) := decide (a[k]?.getD (2^40) ≤ n)

/-- One table probe per bit of the binary region number. -/
def seek (p : Nat → Bool) (base : Nat) : Nat → Nat
  | 0 => base
  | d+1 =>
    let mid := base+2^d
    seek p (if p mid then mid else base) d

variable {g w n : Nat}

theorem finds {p : Nat → Bool} (threshold : ∀ k, p k ↔ k ≤ g)
    (d base : Nat) (left : base ≤ g) (right : g < base+2^d) : seek p base d = g := by
  induction d generalizing base with
  | zero => rw [seek];simp only [Nat.pow_zero] at right;omega
  | succ d ih =>
    rw [seek]
    rw [Nat.pow_succ] at right
    split
    next yes => exact ih _ ((threshold _).mp yes) (by omega)
    next no =>
      have := mt (threshold _).mpr no
      exact ih _ left (by omega)

theorem hit (inRow : Inside w g n) (live : g < groups w) (k : Nat) (fits : n < 2^40) :
    probe (table w) n k ↔ k ≤ g := by
  rw [probe,decide_eq_true_eq,table,List.getElem?_toArray,List.getElem?_map]
  by_cases small : k < groups w
  · rw [List.getElem?_range small,Option.map_some,Option.getD_some]
    constructor
    · intro le
      by_cases before : k ≤ g
      · exact before
      have reach : start w (g+1) ≤ start w k := monotone w (Nat.lt_of_not_ge before)
      exact (Nat.not_lt_of_ge (Nat.le_trans reach le) inRow.2).elim
    · exact fun le => Nat.le_trans (monotone w le) inRow.1
  · rw [List.getElem?_eq_none (by rw [List.length_range];omega),Option.map_none,
      Option.getD_none]
    omega

theorem region_of {d : Nat} (room : groups w ≤ 2^d)
    (fit : n < 2^40) (legal : g < groups w) (atG : Inside w g n) :
    seek (probe (table w) n) 0 d = g :=
  finds (fun k => hit atG legal k fit) _ _ (Nat.zero_le _) (by omega)

theorem exists_region (below : n < total w) : ∃ g < groups w, Inside w g n := by
  unfold total at below
  generalize groups w = m at *
  induction m with
  | zero => rw [start] at below;omega
  | succ m ih =>
    by_cases past : start w m ≤ n
    · exact ⟨m,Nat.lt_succ_self _,past,below⟩
    obtain ⟨g,earlier,ok⟩ := ih (Nat.lt_of_not_ge past)
    exact ⟨g,by omega,ok⟩

def retrieve (w n g : Nat) : Place :=
  ⟨g,(bounds w g).decode (n-start w g)⟩

theorem recovers {q : Place} (ok : q.Valid w) :
    retrieve w (placeRank w q) q.group = q := by
  simp only [retrieve,placeRank,Nat.add_sub_cancel_left,Fields.inverse ok.2]

theorem address (live : g < groups w) (atG : Inside w g n) :
    (retrieve w n g).Valid w ∧ placeRank w (retrieve w n g) = n := by
  obtain ⟨low,high⟩ := atG
  rw [start] at high
  refine ⟨⟨live,Fields.valid (show n-start w g < (bounds w g).volume by omega)⟩,?_⟩
  simp only [retrieve,placeRank,Fields.full]
  omega

def fetch (w : Nat) (data : Array Nat) (n g : Nat) : Place :=
  ⟨g,(bounds w g).decode (n - data[g]?.getD 0)⟩

theorem loaded (live : g < groups w) (n : Nat) :
    fetch w (table w) n g = retrieve w n g := by
  rw [fetch,table,List.getElem?_toArray,List.getElem?_map,List.getElem?_range live]
  rfl

def recover (w d : Nat) (data : Array Nat) (n : Nat) :=
  fetch w data n (seek (probe data n) 0 d)

theorem original {d : Nat} (room : groups w ≤ 2^d)
    {x : Place} (ok : x.Valid w) (fit : placeRank w x < 2^40) :
    recover w d (table w) (placeRank w x) = x := by
  rw [recover,region_of room fit ok.1 (inside ok),loaded ok.1,recovers ok]

end RCompress.Zstd.Joined.Stored.Compact.Layout
