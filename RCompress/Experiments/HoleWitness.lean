import RCompress.Cost.HoleProof
import RCompress.Formats.Brotli.LiteralTrain

namespace RCompress.Brotli.Write.Hole
open PrefixCode Wire Run

def data : Bytes := [1,2,3,4,5,5]

def literalBook (widths : List Nat) (size bits : Nat) : Book :=
  ⟨low size bits,word .shorterFirst widths⟩

def original := literalBook [0,3,3,2,2,2] 25 4023152
def tight := literalBook [0,3,3,3,3,1] 24 12673932
def dense := literalBook [3,2,3,3,3,2] 18 120688

def OmitsZero (b : Book) :=
  ∃ c, (prefixCode 256).accepts c b.bits ∧ (∀ i ∈ events, b.Agrees c i) ∧ ¬c.Active 0

variable {ws : List Nat} {b : Book} {w x : Nat}

theorem certify (legal : (FlatCost.body 256).run (low w x) = some (ws,[]))
    (good : Fits ws 15) (full : used ws 15 = 32768)
    (source : events.all (fun i => 0 < width ws i)) :
    (literalBook ws w x).Sends 256 events ∧
    (width ws 0 = 0 → OmitsZero (literalBook ws w x)) := by
  let c := Code.regular (fastBook .shorterFirst ws good)
  have live : ∀ i ∈ events, (literalBook ws w x).Agrees c i :=
    fun i h => ⟨show 0 < width ws i from of_decide_eq_true (List.all_eq_true.mp source _ h),rfl⟩
  have accepted : (prefixCode 256).accepts c (literalBook ws w x).bits := by
    rw [FlatCost.body,Grammar.run_bind] at legal
    obtain ⟨⟨s,ys⟩,first,next⟩ := Option.bind_eq_some_iff.mp legal
    dsimp only at next
    split at next
    · contradiction
    next mode =>
      rw [Grammar.run_bind] at next
      obtain ⟨⟨a,data⟩,aux,rest⟩ := Option.bind_eq_some_iff.mp next
      have ready : complete 15 ws = some c := by
        rw [complete,dite_eq_left good,ite_eq_left (show used ws 15 = 2^15 from full)]
      apply accept_of_run
      dsimp only at rest
      simp only [literalBook,prefixCode,Grammar.run_bind,first,Option.bind_some,mode,↓reduceIte,
        complex,aux,rest,Grammar.requireSome,ready,Grammar.run_pure]
  exact ⟨⟨_,accepted,live⟩,fun zero =>
    ⟨_,accepted,live,fun pos => Nat.ne_of_gt (show 0 < width ws 0 from pos) zero⟩⟩

theorem baseline :
    original.Sends 256 events ∧ OmitsZero original ∧
    Train.cost original events = 14 ∧ Train.price original events = 39 ∧
    (write original data).length = 13 := by
  have cert := certify (ws := [0,3,3,2,2,2]) (w := 25) (x := 4023152)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨cert.1,cert.2 rfl,by decide +kernel⟩

theorem without :
    tight.Sends 256 events ∧ OmitsZero tight ∧
    Train.cost tight events = 14 ∧ Train.price tight events = 38 ∧
    (write tight data).length = 13 := by
  have cert := certify (ws := [0,3,3,3,3,1]) (w := 24) (x := 12673932)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨cert.1,cert.2 rfl,by decide +kernel⟩

theorem with_zero :
    dense.Sends 256 events ∧ Train.cost dense events = 15 ∧ Train.price dense events = 33 ∧
    (write dense data).length = 12 := by
  have cert := certify (ws := [3,2,3,3,3,2]) (w := 18) (x := 120688)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨cert.1,by decide +kernel⟩

theorem data_size (b : Book) :
    (write b data).length = (66+Train.price b events)/8 := by
  rw [wire_size,Train.bill_eq,show overhead data.length = 58 by decide +kernel]
  change (58+Train.price b events+8)/8 = _
  omega

theorem cheapest_body (rival : b.Sends 256 events) :
    Train.cost tight events ≤ Train.cost b events := by
  obtain ⟨_,read,ok⟩ := rival
  rw [without.2.2.1]
  exact (necessary read ok).2.2.1

theorem global (rival : b.Sends 256 events) :
    Train.price dense events ≤ Train.price b events ∧
    (write dense data).length ≤ (write b data).length := by
  obtain ⟨_,read,ok⟩ := rival
  have bound := (necessary read ok).1
  have best := with_zero.2.2.1
  rw [data_size,data_size]
  omega

theorem required_zero (rival : OmitsZero b) :
    Train.price tight events ≤ Train.price b events ∧
    (write tight data).length ≤ (write b data).length ∧
    (write dense data).length < (write b data).length := by
  obtain ⟨_,read,ok,absent⟩ := rival
  have bound := mt (necessary read ok).2.1 absent
  have a := without.2.2.2.1
  have b := with_zero.2.2.1
  rw [data_size,data_size,data_size]
  omega

theorem decoded (s : Standard) :
    decompress s 6 (packed dense data) = some data ∧
    decompress s 6 (packed tight data) = some data := by
  have ok : fits data := by decide
  rw [packed_eq (xs := data) with_zero.1,packed_eq (xs := data) without.1]
  exact ⟨roundtrip ok with_zero.1 _ (by decide),roundtrip ok without.1 _ (by decide)⟩

end RCompress.Brotli.Write.Hole
