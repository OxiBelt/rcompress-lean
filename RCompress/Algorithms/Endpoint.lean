import RCompress.Algorithms.StopRows

namespace RCompress.LZ.Bellman

/-- Row addresses stay absolute. Only [lo,n] is materialized. -/
def window (table : Table) (lo : Nat) : View := fun i => view table (i-lo)

variable {g : Graph} {p : Price}

def Kernel.set (k : Kernel g p) (lo n : Nat) (table : Table) (j : Nat) :=
  let answer := k.chooseAt n (costs (window table lo)) (lo+j)
  table.setIfInBounds j answer

def Kernel.fill (k : Kernel g p) (lo n : Nat) (table : Table) : Nat → Table
  | 0 => table
  | j+1 => k.fill lo n (k.set lo n table j) j

def Kernel.slice (k : Kernel g p) (lo n : Nat) := k.fill lo n (initial (n-lo)) (n-lo)

variable {lo n i j : Nat} {table : Table}

theorem Kernel.filled (k : Kernel g p) (le : n ≤ g.input.size)
    (size : table.size = n-lo+1) (high : lo+j ≤ n)
    (ok : Certificate (g.stopAt n) p (window table lo) (lo+j)) :
    (k.fill lo n table j).size = n-lo+1 ∧
    Certificate (g.stopAt n) p (window (k.fill lo n table j) lo) lo := by
  induction j generalizing table with
  | zero => exact ⟨size,ok⟩
  | succ j ih =>
    rw [fill]
    apply ih (by simp [set,size]) (by omega)
    rw [← Nat.add_assoc] at ok
    apply ok.extend (by rw [Graph.size_at le];omega)
    · have eq : window (k.set lo n table j) lo (lo+j) =
          k.chooseAt n (costs (window table lo)) (lo+j) := by
        simp [set,window,view,show j < table.size by omega]
      rw [eq]
      exact k.localAt le (by omega) _
    · intro t lt _
      simp [set,window,view,show j ≠ t-lo by omega]

theorem Kernel.certifies (k : Kernel g p) (start : lo ≤ n) (le : n ≤ g.input.size) :
    (k.slice lo n).size = n-lo+1 ∧
    Certificate (g.stopAt n) p (window (k.slice lo n) lo) lo := by
  apply k.filled le (by simp [initial]) (by omega)
  rw [Nat.add_sub_of_le start]
  refine ⟨?_,?_⟩
  · rw [Graph.size_at le]
    simp [window,initial,view,terminal]
  · intro j l u;rw [Graph.size_at le] at u;omega

def rewind (v : View) (n i : Nat) (acc : List Token) : Nat → List Token
  | 0 => acc.reverse
  | fuel+1 =>
    if i < n then
      let t := (v i).first
      rewind v n (i+t.size) (t::acc) fuel
    else acc.reverse

theorem resume_eq {v : View} (ok : Certificate (g.stopAt n) p v lo)
    (le : n ≤ g.input.size) (start : lo ≤ i) (high : i ≤ n) (acc : List Token)
    (fuel : Nat) (room : n-i ≤ fuel) :
    ∃ ts, (g.stopAt n).Route i ts ∧ sum p ts = (v i).score ∧
      rewind v n i acc fuel = acc.reverse ++ ts := by
  have endSize := Graph.size_at le
  have endAt := ok.endCost
  rw [endSize] at endAt
  induction fuel generalizing i acc with
  | zero =>
    have : i = n := by omega
    subst i
    exact ⟨[],Nat.le_of_eq endSize,endAt.symm,by simp [rewind]⟩
  | succ fuel ih =>
    rw [rewind]
    split
    next live =>
      have row := ok.step i start (by omega)
      have progress := row.legal.1.move
      obtain ⟨ts,route,sum,eq⟩ := ih (i := i+(v i).first.size) (by omega) (by omega)
        ((v i).first::acc) (by omega)
      refine ⟨_::ts,⟨row.legal,route⟩,?_,?_⟩
      · rw [sum_cons,sum,row.exact];rfl
      · rw [eq];simp
    next =>
      have : i = n := by omega
      subst i
      exact ⟨[],Nat.le_of_eq endSize,endAt.symm,by simp⟩

def suffix (table : Table) (lo n i : Nat) := rewind (window table lo) n i [] (n-i)

theorem Kernel.suffix_ok (k : Kernel g p) (le : n ≤ g.input.size)
    (start : lo ≤ i) (high : i ≤ n) :
    let result := suffix (k.slice lo n) lo n i
    (g.stopAt n).Route i result ∧
      ∀ ts, (g.stopAt n).Route i ts → sum p result ≤ sum p ts := by
  have cert := (k.certifies (Nat.le_trans start high) le).2
  obtain ⟨ts,path,value,eq⟩ := resume_eq cert le start high [] (n-i) (Nat.le_refl _)
  rw [suffix,eq];simp only [List.reverse_nil,List.nil_append]
  exact ⟨path,fun _ other => value ▸ cert.lower start (by rw [Graph.size_at le];exact high) other⟩

end RCompress.LZ.Bellman
