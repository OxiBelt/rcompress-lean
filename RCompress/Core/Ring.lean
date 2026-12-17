import RCompress.Reference.Stream

namespace RCompress.LZ

/-- The next write position and occupancy are bounded even after
    arbitrarily many rotations. Capacity zero permits literals. -/
structure Ring where
  cells : Array UInt8
  cursor : Nat
  used : Nat
  deriving Repr, BEq

namespace Ring

def create (w : Nat) : Ring := ⟨Array.replicate w 0,0,0⟩

def next (w i : Nat) := if i+1 < w then i+1 else 0

/-- Compute the cursor and occupancy before requesting the element
    update. No subsequent projection needs the original cells. -/
def put (s : Ring) (x : UInt8) : Ring :=
  let w := s.cells.size
  let pos := next w s.cursor
  let filled := min w (s.used+1)
  ⟨s.cells.setIfInBounds s.cursor x,pos,filled⟩

theorem put_equation (s : Ring) (x : UInt8) :
    s.put x = ⟨s.cells.setIfInBounds s.cursor x,next s.cells.size s.cursor,
      min s.cells.size (s.used+1)⟩ := rfl

def loc (w i d : Nat) := if d ≤ i then i-d else i+w-d

def read (s : Ring) (d : Nat) := s.cells[loc s.cells.size s.cursor d]?.getD 0

def load (s : Ring) (xs : Bytes) := xs.foldl put s

def start (w : Nat) (h : Bytes) := load (create w) (retain w h)

structure Holds (s : Ring) (w : Nat) (h : Bytes) : Prop where
  capacity : s.cells.size = w
  cursor : s.cursor < max 1 w
  used : s.used = min w h.length
  lookup : ∀ d, 0 < d → d ≤ s.used → s.read d = h[h.length-d]?.getD 0

variable {s : Ring} {w i d : Nat} {h : Bytes}

theorem initial (w : Nat) : Holds (create w) w [] :=
  ⟨by simp [create],by simp [create];omega,by simp [create],fun d a b => by simp [create] at b;omega⟩

theorem address (lt : i < w) (pos : 0 < d) (le : d ≤ w) : loc w i d < w := by
  unfold loc;split <;> omega

theorem newest (lt : i < w) : loc w (next w i) 1 = i := by
  unfold loc next;split <;> split <;> omega

theorem older (lt : i < w) (pos : 0 < d) (small : d < w) :
    loc w (next w i) (d+1) = loc w i d ∧ i ≠ loc w i d := by
  unfold loc next
  repeat' first | omega | split

theorem Holds.put (ok : Holds s w h) (x : UInt8) : Holds (s.put x) w (h++[x]) := by
  have old := ok.cursor
  have size := ok.used
  refine ⟨by simp [Ring.put,ok.capacity],?_,?_,?_⟩
  · simp only [Ring.put,ok.capacity,next];split <;> omega
  · simp only [Ring.put,ok.capacity,List.length_append,List.length_singleton];omega
  intro d pos valid
  simp only [Ring.put,ok.capacity] at valid
  have room : s.cursor < w := by omega
  simp only [read,Ring.put,Array.size_setIfInBounds,ok.capacity,List.length_append,List.length_singleton]
  cases d with
  | zero => omega
  | succ d =>
    by_cases zero : d = 0
    · subst d
      rw [newest room,Array.getElem?_setIfInBounds_self,
        ite_eq_left (ok.capacity.symm ▸ room : s.cursor < s.cells.size),List.getElem?_append_right (by omega)]
      simp
    · obtain ⟨eq,other⟩ := older room (by omega : 0 < d) (by omega)
      rw [eq,Array.getElem?_setIfInBounds_ne other,List.getElem?_append_left (by omega)]
      have previous := ok.lookup d (by omega) (by omega)
      rw [read,ok.capacity] at previous
      simpa using previous

theorem Holds.load (ok : Holds s w h) (xs : Bytes) : Holds (s.load xs) w (h++xs) := by
  induction xs generalizing s h with
  | nil => simpa [Ring.load] using ok
  | cons x xs ih =>
    simpa [Ring.load,List.append_assoc] using ih (ok.put x)

theorem restored (w : Nat) (h : Bytes) : Holds (start w h) w h := by
  have saved : Holds (start w h) w (retain w h) := by
    simpa [start] using (initial w).load (retain w h)
  have used := saved.used
  rw [retain_length] at used
  refine ⟨saved.capacity,saved.cursor,by omega,?_⟩
  intro d pos le
  rw [saved.lookup d pos le,retain_length,retain,List.getElem?_drop]
  rw [show h.length-w+(min w h.length-d) = h.length-d by omega]

end Ring
end RCompress.LZ
