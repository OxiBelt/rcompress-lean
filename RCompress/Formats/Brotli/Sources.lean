import RCompress.Formats.Brotli.BoundCoding
import RCompress.Algorithms.Indexed

namespace RCompress.Brotli
open LZ

/-- Publicly specified context selection order. An absent map means
    the first dictionary is already first. -/
structure Sources where
  lz : Buffer := #[]
  staticLists : List Dictionary
  contexts : Option (Array Nat) := none

def ordinary (s : Standard) : Sources := { staticLists := [s.dict] }

def Sources.order (d : Sources) (ctx : Nat) : Option (List Dictionary) := do
  match d.contexts with
  | none => some d.staticLists
  | some choices =>
    let index ← choices[ctx]?
    let dict ← d.staticLists[index]?
    return dict :: d.staticLists.eraseIdx index

inductive Static (n : Nat) : List Dictionary → Nat → Bytes → Prop where
  | first {d ds id out} : Dictionary.Ref d n id out → Static n (d::ds) id out
  | later {d : Dictionary} {ds id out} : d.capacity n ≤ id →
    Static n ds (id - d.capacity n) out → Static n (d :: ds) id out

def lookup (n : Nat) : List Dictionary → Nat → Option Bytes
  | [], _ => none
  | d :: ds, id =>
    let cap := d.capacity n
    if id < cap then d.get n id else lookup n ds (id-cap)

theorem lookup_iff {n id : Nat} {ds : List Dictionary} {out : Bytes} :
    lookup n ds id = some out ↔ Static n ds id out := by
  constructor
  · intro e
    induction ds generalizing id with
    | nil => contradiction
    | cons d ds ih =>
      rw [lookup] at e
      split at e
      next => exact .first (Dictionary.get_iff.mp e)
      next le => exact .later (Nat.le_of_not_gt le) (ih e)
  · intro spec
    induction spec with
    | first ref => rw [lookup,ite_eq_left (Dictionary.available.mp ⟨_,ref⟩),Dictionary.get_iff];exact ref
    | later le _ ih => rw [lookup,ite_eq_right (Nat.not_lt.mpr le)];exact ih

structure Environment where
  context : ContextTables
  sources : Sources
  window : Nat
  large : Bool

structure History where
  bytes : Buffer := #[]
  recent : Recent := {}
  deriving Repr, BEq

def History.available (h : History) (w : Nat) := min w h.bytes.size

def History.prior (h : History) (k : Nat) :=
  if k ≤ h.bytes.size then h.bytes[h.bytes.size-k]?.getD 0 else 0

def History.contextID (h : History) (t : ContextTables) (mode : Nat) :=
  Brotli.contextID t mode (h.prior 1) (h.prior 2)

def History.put (h : History) (xs : Bytes) :=
  { h with bytes := h.bytes ++ xs.toArray }

theorem History.put_list (h : History) (xs : Bytes) :
    (h.put xs).bytes.toList = h.bytes.toList ++ xs := by simp [put]

/-- A shared LZ distance starts j bytes before the chronological window.
    Once j bytes have been appended, the same distance addresses the
    start of the window, including the empty-window overlap case. -/
def fromDictionary (dict history : Buffer) (d j n : Nat) : Buffer :=
  let start := dict.size-j
  let head := dict.extract start (start + min j n)
  appendCopy (history ++ head) d (n-j)

def dictionaryHead (dict : Buffer) (j n : Nat) :=
  (dict.toList.drop (dict.size-j)).take (min j n)

theorem dictionary_replay (dict h : Buffer) (d j n : Nat) :
    (fromDictionary dict h d j n).toList =
      let leading := h.toList ++ dictionaryHead dict j n
      leading ++ scalar leading d (n-j) := by
  simp only [fromDictionary, appendCopy_list, Array.toList_append, Array.toList_extract,
    List.extract_eq_take_drop,Nat.add_sub_cancel_left,dictionaryHead]

theorem head_size (dict : Buffer) {j : Nat} (bound : j ≤ dict.size) (n : Nat) :
    (dictionaryHead dict j n).length = min j n := by
  rw [dictionaryHead,List.length_take,List.length_drop,Array.length_toList]
  omega

theorem dictionary_reach (dict h : Buffer) {j w n : Nat}
    (bound : j ≤ dict.size) (spill : j < n) :
    (h.toList ++ dictionaryHead dict j n).length - (min w h.size + j) = h.size - min w h.size := by
  rw [List.length_append,head_size dict bound,Array.length_toList]
  omega

structure Reference where
  tag : Nat
  distance : Nat
  length : Nat
  context : Nat
  deriving Repr, DecidableEq, BEq

def copy (e : Environment) (h : History) (v : Reference) (k : Nat) : Option History := do
  let m := h.available e.window
  let d := v.distance
  let n := v.length
  if d = 0 then none else
    if d ≤ m + e.sources.lz.size then
      if n ≤ k then
        let recent := h.recent
        let bytes := if d ≤ m then appendCopy h.bytes d n
          else fromDictionary e.sources.lz h.bytes d (d-m) n
        return ⟨bytes,recent.record v.tag d⟩
      else none
    else if 4 ≤ n ∧ n ≤ 31 then
      let dicts ← e.sources.order v.context
      let word ← lookup n dicts (d-m-e.sources.lz.size-1)
      if word.length ≤ k then return h.put word
      else none
    else none

inductive CopySpec (e : Environment) (h : History) (v : Reference) : History → Prop where
  | localCopy {out : Bytes} {buf : Buffer} :
    v.distance ≤ h.available e.window → LZ.Copy h.bytes.toList v.distance out →
    out.length = v.length → buf.toList = h.bytes.toList ++ out →
    CopySpec e h v ⟨buf,h.recent.record v.tag v.distance⟩
  | shared {j : Nat} {out : Bytes} {buf : Buffer} :
    0 < j → j ≤ e.sources.lz.size → v.distance = h.available e.window + j →
    (v.length ≤ j ∨ LZ.Copy (h.bytes.toList ++ dictionaryHead e.sources.lz j v.length)
      v.distance out) → out.length = v.length-j →
    buf.toList = h.bytes.toList ++ dictionaryHead e.sources.lz j v.length ++ out →
    CopySpec e h v ⟨buf,h.recent.record v.tag v.distance⟩
  | transformed {ds out} :
    h.available e.window + e.sources.lz.size < v.distance →
    4 ≤ v.length → v.length ≤ 31 → e.sources.order v.context = some ds →
    Static v.length ds (v.distance - h.available e.window - e.sources.lz.size - 1) out →
    CopySpec e h v (h.put out)

end RCompress.Brotli
