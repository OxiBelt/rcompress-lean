import RCompress.Algorithms.Waves.DyadicStorage

namespace RCompress.LZ.Wave.Local

/-- The history at level j stores only the clipped values needed
    to produce level j+1. Column type records the bit width. -/
abbrev Column (w j : Nat) := Recent (Code.Word w j)

inductive Bank (w : Nat) : Nat → Nat → Type
  | done (j : Nat) : Bank w j 0
  | more {j d : Nat} (q : Column w j) (rest : Bank w (j+1) d) : Bank w j (d+1)

namespace Bank

variable {w j d : Nat}

def init (w j : Nat) : (d : Nat) → Bank w j d
  | 0 => .done j
  | d+1 => .more (Recent.init (horizon w j) 0) (init w (j+1) d)

def jump (q : Column w j) (x : Nat) :=
  advance w j x (fun age => Code.load (q.read 0 age))

def feed {j d : Nat} (x : Nat) : Bank w j d → List Nat × Bank w j d
  | .done j => ([x],.done j)
  | .more q rest =>
    let y := jump q x
    let (values,next) := feed y rest
    (x::values,.more (q.push (Code.save _ _ x)) next)

def atLevel (xs : List Op) (w j t : Nat) := Code.save w j (distance xs w j t)

def Holds {j d : Nat} (xs : List Op) (t : Nat) : Bank w j d → Prop
  | .done _ => True
  | .more q rest => q.Holds (horizon w j) t (atLevel xs w j) ∧ Holds xs t rest

def values (xs : List Op) (w t j : Nat) : Nat → List Nat
  | 0 => [distance xs w j t]
  | n+1 => distance xs w j t :: values xs w t (j+1) n

end Bank
end RCompress.LZ.Wave.Local

namespace RCompress.LZ.Wave.Local.Bank

variable {w j d t : Nat} {h v : Bytes} {xs : List Op}

theorem ready (xs : List Op) (w j d : Nat) : Holds xs 0 (init w j d) := by
  induction d generalizing j with
  | zero => trivial
  | succ d ih => exact ⟨Recent.empty ..,ih (j+1)⟩

theorem next (ok : execute h xs = some v) (fit : t+1 ≤ xs.length)
    {q : Column w j} (state : q.Holds (horizon w j) t (atLevel xs w j)) :
    jump q (distance xs w j (t+1)) = distance xs w (j+1) (t+1) := by
  have ref := update ok w j fit (fun age => distance xs w j (t+1-age)) (by intros;rfl)
  rw [← ref,jump,advance,advance]
  split
  next live =>
    have usefulAge := (useful ..).mp live
    have given : distance xs w j (t+1) < w :=
      Nat.lt_of_le_of_lt (Nat.le_add_right ..) usefulAge.2
    have old := (address (w := w) (within xs (2^j) (t+1)) given).2.2
    have pos : 0 < distance xs w j (t+1) :=
      Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) usefulAge.1
    rw [state.fetch _ pos live.2 (Nat.le_of_lt_succ old)]
    exact Code.readback (range ok (Nat.le_trans (Nat.sub_le ..) fit) w j) live
  next => rfl

theorem counted (ok : execute h xs = some v) (fit : t+1 ≤ xs.length)
    {bank : Bank w j d} (prior : Holds xs t bank) :
    let result := feed (distance xs w j (t+1)) bank
    result.1 = values xs w (t+1) j d ∧ Holds xs (t+1) result.2 := by
  induction bank with
  | done => exact ⟨rfl,trivial⟩
  | @more j d q rest ih =>
    obtain ⟨first,tail⟩ := prior
    have ⟨eq,live⟩ := ih tail
    dsimp only [feed,values]
    rw [next ok fit first,eq]
    exact ⟨rfl,Recent.append first,live⟩

theorem size (xs : List Op) (w t j d : Nat) : (values xs w t j d).length = d+1 := by
  induction d generalizing j with
  | zero => rfl
  | succ d ih => rw [values,List.length_cons,ih]

theorem get (xs : List Op) (w t j : Nat) {i d : Nat} (le : i ≤ d) :
    (values xs w t j d)[i]? = some (distance xs w (j+i) t) := by
  induction i generalizing j d with
  | zero => cases d <;> rfl
  | succ i ih =>
    cases d with
    | zero => omega
    | succ d =>
      rw [values,List.getElem?_cons_succ,ih _ (Nat.le_of_succ_le_succ le),
        show j+1+i = j+(i+1) by omega]

end RCompress.LZ.Wave.Local.Bank

namespace RCompress.LZ.Wave.Local.Bank

variable {w j d t : Nat} {xs : List Op}

def slots {j d : Nat} : Bank w j d → Nat
  | .done _ => 0
  | .more q rest => q.slots.size + slots rest

def payload {j d : Nat} : Bank w j d → Nat
  | .done _ => 0
  | @more _ k _ q rest => Code.bits w k * q.slots.size + payload rest

theorem storage {b : Bank w j d} (ok : Holds xs t b) :
    Code.slots w j + slots b = Code.slots w (j+d) ∧
    Code.payload w j + payload b = Code.payload w (j+d) := by
  induction b with
  | done => exact ⟨rfl,rfl⟩
  | @more k l q rest ih =>
    obtain ⟨first,tail⟩ := ok
    obtain ⟨n,m⟩ := ih tail
    rw [slots,payload,first.size,show k+l.succ = k+1+l by omega]
    rw [Code.slots] at n
    rw [Code.payload] at m
    constructor <;> omega

theorem allocated {b : Bank w 0 d} (ok : Holds xs t b) :
    slots b = Code.slots w d ∧ payload b = Code.payload w d := by
  have h := storage ok
  simpa only [Code.slots,Code.payload,Nat.zero_add] using h

theorem lookup {v h : Bytes} (run : execute h xs = some v)
    {b : Bank w 0 d} (ready : Holds xs t b) {x : Op} (hit : xs[t]? = some x) :
    let z := feed (raw w (min (w-1) t) x) b
    Holds xs (t+1) z.2 ∧ z.1.length = d+1 ∧
      ∀ k ≤ d, z.1[k]? = some (distance xs w k (t+1)) := by
  have positive := (List.getElem?_eq_some_iff.mp hit).choose
  rw [cappedStart,initial _ hit]
  obtain ⟨eq,valid⟩ := counted (t := t) run positive ready
  dsimp only
  rw [eq]
  exact ⟨valid,size ..,fun k le => by simpa only [Nat.zero_add] using get xs w (t+1) 0 le⟩

end RCompress.LZ.Wave.Local.Bank
