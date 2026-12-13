import RCompress.Prefix.WidthScan

namespace RCompress.PrefixCode.PM
open Wire

/-- Count left inputs among the first k merged entries. Inspect only
    the touched bytes of the saved row. -/
def rank : List UInt8 → Nat → Nat
  | [],_ => 0
  | x::xs,k =>
    if k ≤ 8 then ((octet x).take k).count true
    else (octet x).count true + rank xs (k-8)

theorem rank_eq (xs : List UInt8) (k : Nat) :
    rank xs k = ((unpack xs).take k).count true := by
  induction xs generalizing k with
  | nil => simp [rank]
  | cons x xs ih =>
    rw [rank,unpack_cons]
    split
    next low =>
      rw [List.take_append_of_le_length (by simpa : k ≤ (octet x).length)]
    next large =>
      rw [List.take_append,List.count_append,octet_length,
        List.take_of_length_le (by rw [octet_length];omega : (octet x).length ≤ k),ih]

theorem rank_pack (bs : Bits) (k : Nat) :
    rank (pack bs) k = (bs.take k).count true := by
  rw [rank_eq,unpack_pack,align,List.take_append,List.count_append]
  simp [List.take_replicate,List.count_replicate]

/-- One packed mask per merge. The reverse pass visits the masks in
    reverse order and has no need to retain the weights. -/
def trace (base front : Prices) : Nat → List (List UInt8)
  | 0 => []
  | n+1 =>
    let m := promote base front
    pack m.mask :: trace base m.values n

def pullMask (mask : List UInt8) (r : Take) : Take :=
  let i := rank mask r.now
  ⟨2*i,(r.now-i)::r.above⟩

def decodeMasks (top : Nat) (masks : List (List UInt8)) :=
  masks.foldr pullMask (Take.mk top [])

theorem recover (base front : Prices) (top n : Nat) :
    decodeMasks top (trace base front n) = solve base top front n := by
  induction n generalizing front with
  | zero => rfl
  | succ n ih =>
    rw [trace,solve]
    simp only [decodeMasks,List.foldr_cons,pullMask,rank_pack] at ih ⊢
    rw [ih];rfl

theorem trace_size (base front : Prices) (n : Nat) : (trace base front n).length = n := by
  induction n generalizing front <;> simp [trace, *]

theorem mask_bound (base front : Prices) (valid : front.length < 2*base.length) (n : Nat) :
    ((trace base front n).map List.length).sum ≤ n*((2*base.length+6)/8) := by
  induction n generalizing front with
  | zero => simp [trace]
  | succ n ih =>
    have up : (promote base front).values.length < 2*base.length := by
      rw [promote_length];omega
    have later := ih _ up
    have size : (promote base front).mask.length = (promote base front).values.length := by
      rw [promote,(fields ..).1,(fields ..).2.1]
    rw [trace,List.map_cons,List.sum_cons,pack_length,size,Nat.succ_mul]
    omega

/-- Number of inspected bytes of a single rank call. -/
def reads : List UInt8 → Nat → Nat
  | [],_ => 0
  | _::xs,k => if k ≤ 8 then 1 else 1 + reads xs (k-8)

theorem reads_eq (xs : List UInt8) (k : Nat) :
    reads xs k = min xs.length (max 1 ((k+7)/8)) := by
  induction xs generalizing k with
  | nil => simp [reads]
  | cons x xs ih =>
    rw [reads,List.length_cons]
    split
    · omega
    · rw [ih];omega

def compact (weights : Prices) (bits : Nat) : List Nat :=
  let ids := order weights
  let xs := adjusted bits (permute weights ids)
  let tags := trace xs xs (bits-1)
  let profile := decodeMasks (2*(xs.length-1)) tags
  restore ids (scan xs.length profile.counts)

theorem compact_eq {weights : Prices} {b : Nat} (depth : 0 < b)
    (many : 2 ≤ weights.length) (room : weights.length ≤ 2^b) :
    compact weights b = train weights b := by
  obtain ⟨perm,sorted⟩ := ranked weights
  have size := permute_size (xs := weights) perm
  have ordered := selected_sorted sorted depth (by omega) (by omega)
  have cap := (feasible (adjusted_sorted sorted b) depth
    (by rw [adjusted_size];omega)).1.2.1
  unfold compact train complete encode selection
  dsimp only
  rw [recover]
  exact congrArg (restore _) (scan_eq ordered cap)

end RCompress.PrefixCode.PM
