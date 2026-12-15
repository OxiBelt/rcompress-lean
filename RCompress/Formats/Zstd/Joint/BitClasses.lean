import RCompress.Formats.Zstd.Joint.BitSearch
import RCompress.Algorithms.Waves.SearchSpace

namespace RCompress.Zstd.Joined
open LZ LZ.Wave RCompress.Zstd.Quotient

def bounded (rows : Book) (k : Nat) :=
  rows.toList.all fun row => row.toList.all fun x => decide (x.toNat < 8*k)

theorem bound {rows : Book} {k : Nat} (ok : bounded rows k) (pos : 0 < k) (i j : Nat) :
    (atCell rows i j).1 < k := by
  have yes (r : Array UInt8) (hit : r.toList.all (fun x => decide (x.toNat < 8*k))) :
      ((r[j]?.getD 0).toNat)/8 < k := by
    cases h : r[j]? with
    | none => exact pos
    | some x =>
      have mem : x ∈ r.toList := List.mem_of_getElem? (by rw [Array.getElem?_toList];exact h)
      have live := of_decide_eq_true (List.all_eq_true.mp hit _ mem)
      rw [Option.getD_some];omega
  rw [atCell]
  dsimp only
  cases h : rows[i]? with
  | none => exact yes #[] (by simp)
  | some xs =>
    exact yes xs (List.all_eq_true.mp ok xs
      (List.mem_of_getElem? (by rw [Array.getElem?_toList];exact h)))

theorem literals : bounded ll 4 := by decide +kernel
theorem matchesBound : bounded ml 3 := by decide +kernel

def Limited (n : Nat) : Late → Prop
  | .raw => True
  | .pending l m p last => p ≤ n ∧ l < 4 ∧ m < 3 ∧ (last = true → l = 0)

theorem update {n : Nat} {s : Late} (ok : Limited n s) (t : Token) :
    Limited (n+1) (move s t).1 := by
  cases t with
  | lit x =>
    cases s with
    | raw => exact True.intro
    | pending l m p last => exact ⟨Nat.succ_le_succ ok.1,ok.2⟩
  | copy d len =>
    have h : (s.resolve 0).1.ll < 4 ∧ (s.done → (s.resolve 0).1.ll = 0) := by
      cases s with
      | raw => exact ⟨by decide,fun _ => rfl⟩
      | pending l m p last =>
        exact ⟨bound literals (by decide) _ _,by simp [Late.done]⟩
    exact ⟨Nat.zero_le _,h.1,bound matchesBound (by decide) _ _,h.2⟩

theorem limited (ts : List Token) : Limited ts.length (account ts).1 := by
  induction ts with
  | nil => exact True.intro
  | cons t ts ih => exact update ih t

end RCompress.Zstd.Joined

namespace RCompress.Zstd.Joined
open LZ

def code : Late → Nat
  | .raw => 0
  | .pending l m n last => (15*n+(if last then m else 3+3*l+m))+1

def restore : Nat → Late
  | 0 => .raw
  | j+1 =>
    let c := j%15
    if c < 3 then .pending 0 c (j/15) true
    else .pending ((c-3)/3) ((c-3)%3) (j/15) false

theorem inverse {n : Nat} {s : Late} (valid : Limited n s) :
    restore (code s) = s ∧ code s < 15*(n+1)+1 := by
  cases s with
  | raw => exact ⟨rfl,Nat.succ_pos _⟩
  | pending l m count last =>
    rw [Limited] at valid
    cases last <;> simp only [code,Bool.false_eq_true,ite_true,ite_false,restore]
    · rw [ite_eq_right (by omega),Late.pending.injEq]
      simp only [and_true];omega
    · rw [ite_eq_left (by omega),Late.pending.injEq]
      have zero := valid.2.2.2 rfl
      simp only [and_true];omega

theorem bits {ts : List Token} (bound : ts.length ≤ 131072) :
    code (account ts).1 < 2^21 ∧
    restore (BitVec.ofNat 21 (code (account ts).1)).toNat = (account ts).1 := by
  have ⟨inv,small⟩ := inverse (limited ts)
  have fit : code (account ts).1 < 2^21 := by omega
  exact ⟨fit,by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit,inv]⟩

end RCompress.Zstd.Joined

namespace RCompress.Zstd.Joined
open LZ LZ.Wave

def keys (n : Nat) := (List.range (15*(n+1)+1)).map restore

theorem label {ts : List Token} {e : Joint.Encoding Late Unit}
    (ok : machine.tariff.Encodes ts e) {n : Nat} (small : ts.length ≤ n) :
    e.state ∈ keys n := by
  obtain rfl := machine.unique.mp ok
  rw [(representation ts).1]
  have ⟨eq,hi⟩ := inverse (limited ts)
  exact List.mem_map.mpr ⟨_,List.mem_range.mpr (by omega),eq⟩

theorem rows (a : Graph) (cap i : Nat) {w : Nat} (wide : 0 < w) :
    let n := a.input.size-i
    (Joint.initial machine.tariff a w cap i).length ≤ (15*(n+1)+1)*((n+1)*w) := by
  let n := a.input.size-i
  have ok := Joint.stored machine.tariff a wide cap i
  have bound := Joint.profiles (states := keys n) ok wide (by
    intro x hit
    have live := ok.valid _ hit
    exact label live.2.2.1 (Joint.path live).1)
  rwa [keys,List.length_map,List.length_range] at bound

end RCompress.Zstd.Joined
