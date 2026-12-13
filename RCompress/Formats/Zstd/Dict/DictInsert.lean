import RCompress.Formats.Zstd.Dict.DictRequest

namespace RCompress.Zstd.Dict.Insert
open Wire

def context (id distance : Nat) (data : Bytes) : Content := ⟨id,⟨distance,4,8⟩,data⟩
def code (xs : Bytes) (n : Nat) : Program := ⟨xs,[⟨xs.length,1,n⟩]⟩
def target (data xs : Bytes) (distance n : Nat) := xs ++ LZ.periodic (data++xs) distance n

variable {id distance n : Nat} {data xs wire : Bytes}

theorem echo (inRange : distance ≤ data.length) (pos : 0 < distance)
    (haveLit : 0 < xs.length) (lo : 3 ≤ n) (fit : xs.length+n ≤ 131072)
    (id : Nat) (r : WindowRule) :
    (code xs n).run (context id distance data) r (target data xs distance n) := by
  have len : (target data xs distance n).length = xs.length+n := by simp [target]
  have use : (Context.mk 131072 data r).allowed (0+xs.length) distance := by
    cases r <;> simp [Context.allowed] <;> split <;> omega
  have copy : LZ.Copy (data++[]++xs) distance (LZ.periodic (data++xs) distance n) := by
    rw [List.append_nil];exact LZ.periodic_spec pos (by rw [List.length_append];omega)
  let state := (context id distance data).repeats
  have rep : Transition state xs.length 1 state := .inr (.inl ⟨haveLit,rfl,rfl⟩)
  have run := Executes.next (q := ⟨xs.length,1,n⟩) (lits := xs) (pool := []) (qs := [])
    (h := []) (c := ⟨131072,data,r⟩) (by simp [sized];omega) rfl rep use
    LZ.periodic_length copy (Executes.last ..)
  refine ⟨by rwa [len],state,?_⟩
  simpa only [state,code,context,target,List.append_nil] using run

def build (id distance n : Nat) (data xs : Bytes) (mode : Use) (hash : Bool) :
    Option (Bytes × Bytes) := do
  let c := context id distance data
  if 0 < xs.length ∧ 3 ≤ n ∧ xs.length+n ≤ 131072 then
    let dictionary ← write .inclusive c compact standard.tables compact_ok
    let word ← transmit id standard.tables mode (code xs n) hash (target data xs distance n)
    return (dictionary,word)
  else none

theorem correct {mode : Use} {hash : Bool} {dict : Bytes}
    (ok : build id distance n data xs mode hash = some (dict,wire)) (r : WindowRule)
    (k : Nat) (parts : List Bytes) (segments : parts.flatten = wire) :
    recover r k dict parts = some (target data xs distance n) ↔ xs.length+n ≤ k := by
  rw [build] at ok;split at ok
  next size =>
    obtain ⟨_,encoded,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,emitted,endAt⟩ := Option.bind_eq_some_iff.mp more
    cases endAt
    rw [write] at encoded;split at encoded
    next good =>
      cases encoded
      have available := freely good r compact.size
      have paid : write r (context id distance data) compact standard.tables compact_ok =
          some ((context id distance data).emit compact) := by rw [write,ite_eq_left available]
      obtain ⟨_,positive,max⟩ := (portable ..).mp good
      have limit : distance ≤ data.length := Nat.le_trans (Nat.le_max_left ..) max
      have legal := echo limit positive.1 size.1 size.2.1 size.2.2 id r
      rw [endToEnd compact_ok paid legal emitted parts segments]
      simp [target]
    next => contradiction
  next => contradiction

end RCompress.Zstd.Dict.Insert
