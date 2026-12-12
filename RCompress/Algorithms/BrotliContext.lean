import RCompress.Formats.Brotli.Builtin

/-!
Quotient of the preceding two literal bytes under arbitrary future
context modes. This is a bound on a standalone context machine, not
a reduction in the LZ history required by the format.
-/
namespace RCompress.Brotli.Context
abbrev Tables := ContextTables
abbrev History := UInt8 × UInt8
abbrev Key := Nat × Nat
abbrev Signature := Nat × Nat × Nat

def key (t : Tables) (y : UInt8) : Key :=
  ((t.high[y.toNat]?.getD 0).toNat, (t.signed[y.toNat]?.getD 0).toNat)

def observe (t : Tables) (h : History) (mode : Nat) := contextID t mode h.1 h.2

def signature (t : Tables) (h : History) : Signature :=
  (h.1.toNat, observe t h 2, observe t h 3)

def recover (m : Nat → Nat) : Signature := (4*m 1 + m 0 % 4,m 2,m 3)

theorem recovery (t : Tables) (h : History) : recover (observe t h) = signature t h := by
  unfold recover signature
  have eq : 4*observe t h 1 + observe t h 0 % 4 = h.1.toNat := by
    change 4*(h.1.toNat / 4) + h.1.toNat%64%4 = h.1.toNat
    omega
  rw [eq]

def push (h : History) (x : UInt8) : History := (x,h.1)

theorem same_modes (t : Tables) (h g : History) :
    signature t h = signature t g ↔ ∀ mode, observe t h mode = observe t g mode := by
  constructor
  · intro eq mode
    obtain ⟨a,b⟩ := Prod.mk.inj eq
    have first := UInt8.toNat_inj.mp a
    have both := Prod.mk.inj b
    match mode with
    | 0 => change h.1.toNat%64 = g.1.toNat%64; rw [first]
    | 1 => change h.1.toNat/4 = g.1.toNat/4; rw [first]
    | 2 => exact both.1
    | 3 => exact both.2
    | _+4 => exact both.2
  · intro eq
    rw [← recovery,← recovery,funext eq]

theorem same_future (t : Tables) (h g : History) (eq : signature t h = signature t g)
    (xs : Bytes) (mode : Nat) :
    observe t (xs.foldl push h) mode = observe t (xs.foldl push g) mode := by
  cases xs with
  | nil => exact (same_modes t h g).mp eq _
  | cons x xs =>
    have first := UInt8.toNat_inj.mp (Prod.mk.inj eq).1
    simp only [List.foldl_cons,push,first]

def octets := (List.range 256).map UInt8.ofNat

theorem all_octets (x : UInt8) : x ∈ octets :=
  List.mem_map.mpr ⟨x.toNat,List.mem_range.mpr x.toNat_lt,UInt8.ofNat_toNat⟩

theorem distinct_octets : octets.Nodup := by
  unfold octets List.Nodup
  rw [List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ List.pairwise_lt_range
  intro i j hi hj lt eq
  have one := List.mem_range.mp hi
  have two := List.mem_range.mp hj
  have e := congrArg UInt8.toNat eq
  rw [UInt8.toNat_ofNat',UInt8.toNat_ofNat'] at e
  omega

def keys (t : Tables) : List Key := (octets.map (key t)).eraseDups

def pack (t : Tables) (h : History) := 16*h.1.toNat + (keys t).idxOf (key t h.2)

def unpackNew (state : Nat) := UInt8.ofNat (state/16)

def fromKey (t : Tables) (x : UInt8) (k : Key) (mode : Nat) :=
  match mode with
  | 0 => x.toNat % 64
  | 1 => x.toNat / 4
  | 2 => (t.low[x.toNat]?.getD 0).toNat ||| k.1
  | _ => (t.signed[x.toNat]?.getD 0).toNat * 8 ||| k.2

def current (t : Tables) (state mode : Nat) :=
  fromKey t (unpackNew state) ((keys t)[state%16]?.getD (0,0)) mode

def advance (t : Tables) (state : Nat) (x : UInt8) := pack t (x,unpackNew state)

variable {t : Tables}

theorem key_in (t : Tables) (x : UInt8) : key t x ∈ keys t :=
  List.mem_eraseDups.mpr (List.mem_map.mpr ⟨x,all_octets x,rfl⟩)

theorem pack_parts (small : (keys t).length ≤ 16) (h : History) :
    pack t h < 4096 ∧ unpackNew (pack t h) = h.1 ∧
    (keys t)[pack t h % 16]?.getD (0,0) = key t h.2 := by
  have lt := List.idxOf_lt_length_of_mem (key_in t h.2)
  have size : h.1.toNat < 256 := h.1.toNat_lt
  unfold pack unpackNew
  refine ⟨by omega,?_,?_⟩
  · rw [show (16*h.1.toNat + (keys t).idxOf (key t h.2))/16 = h.1.toNat by omega]
    exact UInt8.ofNat_toNat
  · rw [show (16*h.1.toNat + (keys t).idxOf (key t h.2))%16 = (keys t).idxOf (key t h.2)
          by omega,List.getElem?_eq_getElem lt,List.getElem_idxOf lt]
    rfl

theorem packed_observe (small : (keys t).length ≤ 16) (h : History) (mode : Nat) :
    current t (pack t h) mode = observe t h mode := by
  have info := pack_parts small h
  rw [current,info.2.1,info.2.2]
  rfl

theorem packed_future (small : (keys t).length ≤ 16) (h : History) (xs : Bytes) :
    xs.foldl (advance t) (pack t h) = pack t (xs.foldl push h) := by
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,List.foldl_cons,advance,(pack_parts small h).2.1]
    exact ih _

/-- Deduplication with explicit membership and uniqueness proofs. -/
def distinct : List Signature → List Signature
  | [] => []
  | x :: xs => if x ∈ xs then distinct xs else x :: distinct xs

theorem mem_distinct {x : Signature} {xs : List Signature} :
    x ∈ distinct xs ↔ x ∈ xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [distinct]
    split <;> simp only [List.mem_cons,ih] <;> grind

theorem distinct_unique (xs : List Signature) : (distinct xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    rw [distinct]
    split
    · exact ih
    next ne => exact List.nodup_cons.mpr ⟨mt mem_distinct.mp ne,ih⟩

def row (t : Tables) (x : UInt8) := distinct (octets.map fun y => signature t (x,y))
def states (t : Tables) := octets.flatMap (row t)

theorem row_witness {x : UInt8} {s : Signature} (mem : s ∈ row t x) :
    ∃ y, signature t (x,y) = s := by
  obtain ⟨y,_,eq⟩ := List.mem_map.mp (mem_distinct.mp mem)
  exact ⟨y,eq⟩

theorem states_unique (t : Tables) : (states t).Nodup := by
  rw [states,List.Nodup,List.pairwise_flatMap]
  refine ⟨fun _ _ => distinct_unique _,?_⟩
  apply List.Pairwise.imp _ distinct_octets
  intro a b diff x hx y hy eq
  obtain ⟨_,rfl⟩ := row_witness hx
  obtain ⟨_,rfl⟩ := row_witness hy
  exact diff (UInt8.toNat_inj.mp (Prod.mk.inj eq).1)

/-- Any implementation that can answer *all* modes from its stored
    state alone needs at least one state per distinct signature. -/
theorem minimum (encode : History → Nat) (decode : Nat → Nat → Nat) (cap : Nat)
    (fits : ∀ h, encode h < cap) (exact : ∀ h m, decode (encode h) m = observe t h m) :
    (states t).length ≤ cap := by
  have sub : states t ⊆ (List.range cap).map (fun i => recover (decode i)) := by
    intro s mem
    obtain ⟨x,_,inside⟩ := List.mem_flatMap.mp mem
    obtain ⟨y,rfl⟩ := row_witness inside
    refine List.mem_map.mpr ⟨_,List.mem_range.mpr (fits (x,y)),?_⟩
    rw [funext (exact (x,y)),recovery]
  simpa using (states_unique t).length_le_of_subset sub

end RCompress.Brotli.Context
