import RCompress.Algorithms.Credit.SpanIndex

namespace RCompress.LZ.Credit

def collect (js : List Nat) (a : Array UInt8) := js.map (fun j => a[j]?.getD 0)

def scatter : List Nat → Bytes → Array UInt8 → Array UInt8
  | j::js, x::xs, a => scatter js xs (a.setIfInBounds j x)
  | _, _, a => a

variable {ts : List Token} {js : List Nat} {h g xs : Bytes} {j : Nat} {a : Array UInt8}

theorem scatter_size (js : List Nat) (xs : Bytes) (a : Array UInt8) :
    (scatter js xs a).size = a.size := by
  induction js generalizing xs a with
  | nil => rfl
  | cons j js ih =>
    cases xs with
    | nil => rfl
    | cons => rw [scatter,ih,Array.size_setIfInBounds]

theorem untouched (missing : j ∉ js) (xs : Bytes) (a : Array UInt8) :
    (scatter js xs a)[j]? = a[j]? := by
  induction js generalizing xs a with
  | nil => rfl
  | cons i is ih =>
    cases xs with
    | nil => rfl
    | cons =>
      simp only [List.mem_cons,not_or] at missing
      rw [scatter,ih missing.2,Array.getElem?_setIfInBounds_ne (Ne.symm missing.1)]

theorem identity (uniq : js.Nodup) (range : ∀ j ∈ js, j < a.size)
    (len : xs.length = js.length) :
    collect js (scatter js xs a) = xs := by
  induction js generalizing xs a with
  | nil => simp [collect,List.length_eq_zero_iff.mp len]
  | cons j js ih =>
    obtain ⟨miss,tail⟩ := List.nodup_cons.mp uniq
    obtain ⟨head,rest⟩ := List.forall_mem_cons.mp range
    cases xs with
    | nil => simp at len
    | cons x xs =>
      have eq := ih (xs := xs) (a := a.setIfInBounds j x) tail
        (by rwa [Array.size_setIfInBounds]) (by simpa using len)
      rw [collect,scatter,List.map_cons,untouched miss,Array.getElem?_setIfInBounds_self,
        ite_eq_left head,Option.getD_some]
      exact congrArg (x :: ·) eq

def pack (ts : List Token) (h : Bytes) : Bytes :=
  collect (indices ts) h.reverse.toArray

def inflate (ts : List Token) (values : Bytes) : Bytes :=
  (scatter (indices ts) values (Array.replicate (bill ts).seed 0)).toList.reverse

theorem pack_size (ts : List Token) (h : Bytes) :
    (pack ts h).length = (indices ts).length := by simp [pack,collect]

theorem inflate_size (ts : List Token) (values : Bytes) :
    (inflate ts values).length = (bill ts).seed := by simp [inflate,scatter_size]

theorem onto (len : xs.length = (indices ts).length) : pack ts (inflate ts xs) = xs := by
  rw [pack,inflate,List.reverse_reverse,Array.toArray_toList]
  exact identity (unique ts) (fun j hit => by
    rw [Array.size_replicate];exact below (membership.mp hit)) len

theorem sameKeys (a : (bill ts).seed ≤ h.length) (b : (bill ts).seed ≤ g.length) :
    pack ts h = pack ts g ↔ Agree (Touches ts) h g := by
  simp only [pack,collect,List.map_inj_left,List.getElem?_toArray,membership,Agree]
  constructor
  · intro eq j hit
    have small := below hit
    have e := eq _ hit
    rw [List.getElem?_eq_getElem (by rw [List.length_reverse];omega),
      List.getElem?_eq_getElem (by rw [List.length_reverse];omega)]
    rw [List.getElem?_eq_getElem (by rw [List.length_reverse];omega),
      List.getElem?_eq_getElem (by rw [List.length_reverse];omega)] at e
    exact congrArg some e
  · intro eq j mem
    rw [eq j mem]

end RCompress.LZ.Credit
