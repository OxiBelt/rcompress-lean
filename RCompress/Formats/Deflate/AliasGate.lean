import RCompress.Formats.Deflate.AliasRace

namespace RCompress.Deflate.Variant.Dual
open LZ Wire RCompress.Deflate.Dynamic

variable {ts : List Token} {a b : Nat} {h out : Bytes} {k : Nat}

theorem route (valid : Ready fixedLL fixedD ts) (r : Race.Result Bool)
    (path : r.path = costs ts)
    (used : r.header = if r.path = .merged then header ts true else header ts false) :
    produce ts r = encode ts := by
  rw [produce,used,path,eval valid,encode]
  cases h : switch ts with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte,reduceCtorEq,header,Learn.book,Learn.identity]
    rfl
  | true =>
    rw [ite_eq_left rfl,ite_eq_left rfl]
    unfold bytes winner
    cases choice ts with
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte,reduceCtorEq,header,trial,Learn.book,Learn.identity]
    | true => rfl

theorem run_eq (valid : Ready fixedLL fixedD ts) (low : a ≤ (header ts false).length)
    (high : b ≤ (header ts true).length) :
    produce ts (task ts a b) = encode ts := by
  have same := Race.simulation (p := rates ts) (u := fun _ => header ts false)
    (v := fun _ => header ts true) low high
  rw [task,same]
  exact route valid (Race.reference (rates ts) a b (header ts false) (header ts true))
    (by simp only [Race.reference,costs]) (retained ts a b)

theorem runs (ts : List Token) (low : a ≤ (header ts false).length)
    (high : b ≤ (header ts true).length) :
    (task ts a b).calls = Race.budget (rates ts) a b (header ts false).length
      (header ts true).length := by
  rw [task,Race.simulation (p := rates ts) (u := fun _ => header ts false)
    (v := fun _ => header ts true) low high]
  rfl

def screened (ts : List Token) := produce ts (task ts 83 83)

theorem screened_eq (valid : Ready fixedLL fixedD ts) :
    screened ts = encode ts := run_eq valid (floor ..) (floor ..)

theorem screened_roundtrip (source : Expands limits h ts out) (room : out.length ≤ k)
    (suffix : Bytes) :
    receive .complete 32768 h k (screened ts++suffix) = some (out,suffix) := by
  rw [screened_eq (fixed_ready source)]
  exact roundtrip source room _

end RCompress.Deflate.Variant.Dual
