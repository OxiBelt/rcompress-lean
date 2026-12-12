import RCompress.Formats.Brotli.Fill

namespace RCompress.Brotli
open Wire

def storedSize (n : Nat) := n + 3*((n+65535)/65536) + 1

theorem direct_size (xs : Bytes) : (directStore xs).length = storedSize xs.length :=
  putRaw_size true xs

namespace Uniform

theorem fill_size (b : UInt8) (n : Nat) :
    (fill b n).length = (77 + 4*extra n + (Band.selected inserts n).width) / 8 := by
  simp only [fill,write_size,fillCommand,tailOf,List.length_append,Band.tailBits,low_length]
  rfl

theorem fill_bound (b : UInt8) {n : Nat} (hi : n ≤ 16777216) :
    9 ≤ (fill b n).length ∧ (fill b n).length ≤ 13 := by
  obtain ⟨cell,idx,_⟩ := Band.locate inserts_ok (Nat.zero_le n) (by omega)
  have cap : inserts.all (fun c => decide (c.width ≤ 24)) = true := by decide +kernel
  have : cell.width ≤ 24 := of_decide_eq_true (List.all_eq_true.mp cap _ (List.mem_of_getElem? idx))
  rw [fill_size,Band.selected_at idx]
  have : extra n ≤ 2 := by unfold extra; grind
  omega

def Candidate (f : UInt8 → Nat → Bytes) :=
  ∀ (ctx : ContextTables) (src : Sources) (b : UInt8) (n : Nat),
    0 < n → n ≤ 16777216 → Stream ctx src false (f b n) (List.replicate n b)

theorem fill_candidate : Candidate fill := fun ctx src b _ lo hi => fill_spec ctx src b lo hi

def choose (f : UInt8 → Nat → Bytes) (xs : Bytes) : Bytes :=
  match xs with
  | [] => directStore []
  | b :: rest =>
    let n := rest.length+1
    if n ≤ 16777216 ∧ rest.all (· == b) then
      let small := f b n
      if small.length < storedSize n then small else directStore xs
    else directStore xs

theorem choose_ok {f : UInt8 → Nat → Bytes} (candidate : Candidate f)
    (ctx : ContextTables) (src : Sources) (xs : Bytes) :
    Stream ctx src false (choose f xs) xs ∧ (choose f xs).length ≤ storedSize xs.length := by
  have raw (ys : Bytes) : Stream ctx src false (directStore ys) ys ∧
      (directStore ys).length ≤ storedSize ys.length := by
    exact ⟨by rw [directStore_eq];apply store_spec,Nat.le_of_eq (direct_size _)⟩
  cases xs with
  | nil => exact raw _
  | cons b rest =>
    simp only [choose]
    split
    next same =>
      split
      next smaller =>
        have e : b :: rest = List.replicate (rest.length+1) b := by
          rw [List.replicate_succ]
          exact congrArg (b :: ·) (List.eq_replicate_iff.mpr
            ⟨rfl,fun x hx => eq_of_beq (List.all_eq_true.mp same.2 _ hx)⟩)
        exact ⟨e.symm ▸ candidate ctx src b (rest.length+1) (by omega) same.1,
          Nat.le_of_lt smaller⟩
      next => exact raw _
    next => exact raw _

theorem choose_roundtrip {f : UInt8 → Nat → Bytes} (candidate : Candidate f)
    (s : Standard) {xs : Bytes} {limit : Nat} (ok : xs.length ≤ limit) :
    decompress s limit (choose f xs) = some xs :=
  decode_iff.mpr ⟨ok,(choose_ok candidate _ _ _).1⟩

end Uniform
end RCompress.Brotli
