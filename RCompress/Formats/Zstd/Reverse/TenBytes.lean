import RCompress.Formats.Zstd.Reverse.EarlyParity

namespace RCompress.Zstd.Backward.Floor
open LZ Wave Wave.Joint RCompress.Zstd.Joined RCompress.Zstd.Quotient

def measure (ts : List Token) (vs : List Nat) :=
  literalSize (Group.pool ts) + sectionSize (tally (retag (Group.groups 0 ts) vs))

variable {ts : List Token} {v : Bytes} {vs : List Nat} {r t : Repeats}

theorem measured (legal : Expands Group.limits [] ts v)
    (ok : Realizes r (asks 0 ts) vs t) (small : v.length ≤ 131072) :
    measure ts vs = (Search.serialize ts vs).length := by
  have wire := (Group.section_ok false none (trace legal ok small) small).2.2.2.2
  rw [measure,Search.serialize,List.length_append,literal_eq,size_eq (qs := retag (Group.groups 0 ts) vs) wire]

namespace Ten

def source : Bytes := [0,0,0,0,0,0,1,1,1,1]
def plan : List Token := [.lit 0,.copy 1 5,.lit 1,.copy 1 3]

def check (xs : List Token) := decide (10 ≤ Stored.measured xs) &&
  (assignments initial (asks 0 xs)).all fun z =>
    let n := measure xs z.1
    decide (9 ≤ n ∧ (n = 9 → xs = plan))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem census : (LZ.enumerate Group.limits [] source).all check := by decide +kernel

theorem room : source.length ≤ 131072 := by decide +kernel

theorem base (ok : Expands Group.limits [] ts source) : 10 ≤ (Stored.body ts).length := by
  have test := List.all_eq_true.mp census _ (LZ.mem_enumerate.mpr ok)
  rw [← Stored.stored ok room]
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp test).1

theorem fee (ok : Expands Group.limits [] ts source)
    (tags : Realizes initial (asks 0 ts) vs t) :
    9 ≤ (Search.serialize ts vs).length ∧ ((Search.serialize ts vs).length = 9 → ts = plan) := by
  have test := List.all_eq_true.mp census _ (LZ.mem_enumerate.mpr ok)
  rw [← measured ok tags room]
  exact of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp test).2 _
    (assignments_iff.mpr tags))

set_option maxRecDepth 4096 in
theorem known : Expands Group.limits [] plan source ∧
    Realizes initial (asks 0 plan) [1,1] initial ∧
    (Search.serialize plan [1,1]).length = 9 ∧
    (Stored.body plan).length = 10 ∧ (selectBlock true source).bytes.length = 13 := by
  rw [← LZ.decode_iff,← assignments_iff]
  decide +kernel

def request (w : Nat) := Joined.Request.full source 17 w
def issues (w : Nat) := Direct.Period.cost w 131071 plan
def plain (w : Nat) := Direct.Immediate.issues w source

variable {w : Nat} {p : Price}

theorem compressed (wide : 0 < w) :
    Search.Physical (Search.Wire.fresh (request w)) (request w).work.domain (9,issues w) := by
  have valid := known.1
  have prog := Rebase.maximal valid (Rebase.window valid)
  have ⟨run,len,_⟩ := Direct.optimal (Direct.live (prog.read valid) wide)
  exact ⟨plan,valid,_,_,known.2.1,known.2.2.1,_,prog,_,run,
    len.trans (Direct.Period.result valid wide _).symm⟩

theorem lower (wide : 0 < w)
    (ok : Search.Physical (Search.Wire.fresh (request w)) (request w).work.domain p) :
    9 ≤ p.1 ∧ plain w ≤ p.2 ∧ (p.1 = 9 → issues w ≤ p.2) := by
  have min := Search.Wire.plain_low (q := p) (fun _ h => h) ok
  obtain ⟨xs,live,values,last,real,len,ops,prog,tasks,run,i⟩ := ok
  have cost := fee live real
  rw [len] at cost
  refine ⟨cost.1,min,?_⟩
  intro best
  have eq := cost.2 best
  subst xs
  rw [issues,Direct.Period.result known.1 wide,← i]
  exact Direct.lower (prog.keeps run)

end Ten
end RCompress.Zstd.Backward.Floor
