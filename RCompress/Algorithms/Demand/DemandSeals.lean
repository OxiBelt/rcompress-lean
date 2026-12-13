import RCompress.Algorithms.Demand.DemandRun
import RCompress.Checksum.EndpointProfiles
import RCompress.Algorithms.CRCParallel
import RCompress.Algorithms.RankStore
import RCompress.Algorithms.AdlerReset

namespace RCompress.CRC

def reset (p s : Word) (n : Nat) :=
  if p = init then s else s ^^^ jump n (init ^^^ p)

theorem restore (h xs : Bytes) :
    reset (run init h) (run init (h++xs)) xs.length = run init xs := by
  rw [reset,append]
  split
  next eq => rw [eq]
  next => exact (stepDelta init _ _).symm

end RCompress.CRC

namespace RCompress.LZ.Demand

def crcPlan := CRC.Pivot.reach 0 258 true 4

def crcOps : Updates CRC.Word :=
  CRC.scheduleWith ((CRC.Pivot.pack crcPlan).hybrid crcPlan)

theorem crcRule : Preserves crcOps (CRC.run CRC.init) :=
  CRC.Pivot.preservesFlat (p := crcPlan) rfl (by decide) _

inductive Policy
  | fetch
  | serial
  | parallel
  deriving BEq, Repr

def Policy.mode : Policy → Restore CRC.Word
  | .fetch => noRestore CRC.init
  | .serial => reflected
  | .parallel => CRC.Project.parallel

theorem Policy.valid (c : Policy) : c.mode.Valid (CRC.run CRC.init) := by
  cases c
  · exact noRestore_ok _ _
  · exact reflected_ok _
  · exact CRC.Project.applies _

def sumMode (recover : Bool) := if recover then paired else noRestore Adler.start

theorem sumValid (recover : Bool) : (sumMode recover).Valid (Adler.run Adler.start) := by
  cases recover
  · exact noRestore_ok _ _
  · exact paired_ok

def Summary.crc (v : Summary CRC.Word) :=
  CRC.finish (CRC.reset v.before v.after v.length)

def Summary.adler (v : Summary Adler.Pair) :=
  Adler.value (Adler.reset v.before v.after v.length)

theorem crc_eq (h xs : Bytes) : (meaning (CRC.run CRC.init) h xs).crc = CRC.digest xs := by
  rw [Summary.crc];simp only [meaning,CRC.restore];rfl

theorem adler_eq (h xs : Bytes) :
    (meaning (Adler.run Adler.start) h xs).adler = Adler.digest xs := by
  rw [Summary.adler];simp only [meaning,Adler.restore];rfl

def crc (policy : Policy) (p : Limits) (h : Bytes) (k : Nat) (ts : List Token) :=
  (run p crcOps policy.mode CRC.init h k ts).map fun v => (v.length,v.crc)

def adler (recover : Bool) (p : Limits) (h : Bytes) (k : Nat) (ts : List Token) :=
  (run p (Adler.emitter false) (sumMode recover) Adler.start h k ts).map fun v =>
    (v.length,v.adler)

variable {p : Limits} {k n v : Nat} {h : Bytes} {ts : List Token}

theorem crc_iff (policy : Policy) :
    crc policy p h k ts = some (n,v) ↔
    ∃ xs, Expands p h ts xs ∧ xs.length ≤ k ∧ xs.length = n ∧ CRC.digest xs = v := by
  have hit (s : Summary CRC.Word) := run_iff (answer := s) (p := p) (k := k) (h := h) (ts := ts) crcRule policy.valid
  rw [crc,Option.map_eq_some_iff]
  constructor
  · rintro ⟨s,ok,eq⟩
    cases eq
    obtain ⟨xs,e,b,rfl⟩ := (hit s).mp ok
    exact ⟨xs,e,b,rfl,(crc_eq h xs).symm⟩
  · rintro ⟨xs,e,b,rfl,rfl⟩
    exact ⟨_,(hit (meaning (CRC.run CRC.init) h xs)).mpr ⟨xs,e,b,rfl⟩,by rw [crc_eq];rfl⟩

theorem adler_iff (recover : Bool) :
    adler recover p h k ts = some (n,v) ↔
    ∃ xs, Expands p h ts xs ∧ xs.length ≤ k ∧ xs.length = n ∧ Adler.digest xs = v := by
  have hit (s : Summary Adler.Pair) := run_iff (answer := s) (p := p) (k := k) (h := h) (ts := ts) (Adler.verified false) (sumValid recover)
  rw [adler,Option.map_eq_some_iff]
  constructor
  · rintro ⟨s,ok,eq⟩
    cases eq
    obtain ⟨xs,e,b,rfl⟩ := (hit s).mp ok
    exact ⟨xs,e,b,rfl,(adler_eq h xs).symm⟩
  · rintro ⟨xs,e,b,rfl,rfl⟩
    exact ⟨_,(hit (meaning (Adler.run Adler.start) h xs)).mpr ⟨xs,e,b,rfl⟩,by rw [adler_eq];rfl⟩

end RCompress.LZ.Demand
