import RCompress.Formats.Deflate.ReducedTariff

namespace RCompress.Deflate.Describe.Pulse.Trial

/-- Perturb the seven knot ordinates, fixing the ordinate at one. -/
def move (z u v w x t : Int) : Bank :=
  ⟨(48+z).toNat,(2-z-u).toNat,(1+2*u-v).toNat,(10+2*v-u-w).toNat,
   (4+2*w-v-x).toNat,(9+2*x-w-t).toNat,(7+t-x).toNat⟩

def center := move 0 0 0 0 0 0

def alternatives : List Bank :=
  [move 1 0 0 0 0 0, move 0 0 0 0 0 1,
   move 0 1 0 0 0 0, move 0 0 1 0 0 0, move 0 0 0 1 0 0, move 0 0 0 0 1 0,
   move 0 0 1 (-1) 0 0, move 0 0 0 1 (-1) 0, move 0 0 1 (-1) 1 0] ++
   ([(1,-3),(1,-2),(1,-1),(2,-1)] : List (Int × Int)).flatMap fun (u,v) =>
     [move 0 u v 0 0 0, move 0 u v (-v) 0 0, move 0 u v (-v) v 0]

theorem distinct : (center :: alternatives).Nodup := by decide +kernel

def pieces (x : Bank) :=
  Box.many (x.fixed-(x.c+x.d+x.e+x.full)) 0 ++ Box.many x.a 7 ++ Box.many x.b 8 ++
  Box.many x.c 3 ++ Box.many x.d 4 ++ Box.many x.e 5 ++ Box.many (x.full-x.a-x.b) 6

theorem counts : ∀ x ∈ center :: alternatives, collect (pieces x) = x := by
  decide +kernel

end RCompress.Deflate.Describe.Pulse.Trial

namespace RCompress.Deflate.Describe.Pulse.Trial
open RCompress.Deflate.Dynamic PrefixCode

def layout (x : Bank) :=
  (pieces x).flatMap (fun b => b.expand ++ [0])

def literals (x : Bank) :=
  layout x ++ List.replicate (256-(layout x).length) 0 ++
  if x.eval 1 0 = 185 then [2,6,7,9,9] else [2,6,7,0,0]

def book (x : Bank) := make .complete 261 (literals x ++ [0])

def check (x : Bank) :=
  match book x with
  | none => false
  | some b =>
    decide (b.literals.length = 261 ∧ b.distances = [0] ∧
      Legal .complete b.literals b.distances ∧ used b.literals 15 = 32768 ∧
      stats (batches (Joint.input b)) 8 = x)

theorem checked : (center::alternatives).all check = true := by
  decide +kernel

end RCompress.Deflate.Describe.Pulse.Trial

namespace RCompress.Deflate.Describe.Pulse.Trial
open RCompress.Deflate.Dynamic PrefixCode

def view (b : Books) := stats (batches (Joint.input b)) 8

def Realized (x : Bank) (b : Books) :=
  book x = some b ∧ view b = x ∧ b.literals.length = 261 ∧ b.distances = [0] ∧
  CountsOK b ∧ Legal .complete b.literals b.distances ∧ used b.literals 15 = 32768 ∧
  ∃ bits, HeaderSpec .complete b bits ∧ ∀ suffix,
    readHeader .complete (bits ++ suffix) = some (b,suffix)

theorem physical (x : Bank) (mem : x ∈ center::alternatives) :
    ∃ b, Realized x b := by
  have ok := List.all_eq_true.mp checked x mem
  unfold check at ok
  cases got : book x with
  | none => simp [got] at ok
  | some b =>
    rw [got] at ok
    obtain ⟨l,d,legal,full,hit⟩ := of_decide_eq_true ok
    have size : CountsOK b := by simp [CountsOK,l,d]
    obtain ⟨bits,_,spec⟩ := write_exists size legal
    exact ⟨b,got,hit,l,d,size,legal,full,bits,spec,
      fun _ => header_iff.mpr ⟨_,spec,rfl⟩⟩

end RCompress.Deflate.Describe.Pulse.Trial

namespace RCompress.Deflate.Describe.Pulse.Trial
open Wire PrefixCode LZ RCompress.Deflate.Dynamic

def sample (b : Books) :=
  ((List.range 256).map UInt8.ofNat).filter fun byte => width b.literals byte.toNat == 8

def emitBlock (b : Books) (fields : Bits) :=
  pack (true :: false :: true :: (fields ++ body b.ll b.dd ((sample b).map Token.lit)))

theorem stream {b : Books} {fields : Bits} (head : HeaderSpec .complete b fields)
    (valid : Legal .complete b.literals b.distances) :
    Stream .complete 32768 [] (sample b) (emitBlock b fields) := by
  have ready : Ready b.ll b.dd ((sample b).map Token.lit) := by
    refine ⟨valid.1,?_⟩
    intro t mem
    obtain ⟨u,seen,rfl⟩ := List.mem_map.mp mem
    have h : width b.literals u.toNat = 8 := beq_iff_eq.mp (List.mem_filter.mp seen).2
    change 0 < width b.literals u.toNat
    rw [h];decide
  have validBlock : Block .complete 32768 0 [] true (sample b)
      (true :: false :: true :: (fields ++ body b.ll b.dd ((sample b).map Token.lit))) :=
    .dynamic head ⟨_,body_encoding.mpr ⟨ready,rfl⟩,LZ.literals limits [] _⟩
  exact (StreamBits.last validBlock).pack

theorem wire {x : Bank} {b : Books} (h : Realized x b) :
    ∃ fields, write .complete b menu = some fields ∧
      Gzip.decode (sample b).length (Gzip.wrap {} (sample b) (emitBlock b fields)) =
        some (sample b) := by
  obtain ⟨_,_,_,_,size,legal,_⟩ := h
  obtain ⟨bits,ok,head⟩ := write_exists size legal
  exact ⟨_,ok,Gzip.decode_iff.mpr ⟨Nat.le_refl _,(Gzip.wrap_spec Gzip.default_valid
    (stream head legal)).file⟩⟩

end RCompress.Deflate.Describe.Pulse.Trial
