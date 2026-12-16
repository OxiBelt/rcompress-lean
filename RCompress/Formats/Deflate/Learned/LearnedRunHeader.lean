import RCompress.Formats.Deflate.Learned.LearnedSeven

namespace RCompress.Deflate.Learned.Run
open LZ Wave Wave.Joint RCompress.Wire RCompress.Deflate.Dynamic

/-- False uses a one-byte preset. True emits the seed itself. -/
def lead (fresh : Bool) := fresh.toNat
def size (fresh : Bool) := 70 + lead fresh
def zeros (n : Nat) : Bytes := List.replicate n 0
def history (fresh : Bool) := if fresh then [] else zeros 1
def query (fresh : Bool) :=
  JointFixed.Request.full (history fresh) (zeros (size fresh)) 1 (size fresh) 1

def shift (fresh : Bool) := if fresh then 105 else 3
def widths (fresh : Bool) :=
  [1] ++ List.replicate (shift fresh) 0 ++ [2,3,4,5,6,7] ++
    List.replicate (249-shift fresh) 0 ++ [8] ++ List.replicate 7 0 ++ [8]

def table (fresh : Bool) : Books :=
  ⟨widths fresh,[1],by cases fresh <;> decide +kernel,by decide +kernel⟩

def header (fresh : Bool) :=
  if fresh then low 150 520183996984485150027385659285809653969665032
  else low 151 1040368403317736813570707139475383282290998280

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem parsed (fresh : Bool) :
    (readHeader .complete (header fresh)).map (fun (b,r) => (b.literals,b.distances,r)) =
      some (widths fresh,[1],[]) := by cases fresh <;> decide +kernel

theorem valid (fresh : Bool) : HeaderSpec .complete (table fresh) (header fresh) := by
  have read : readHeader .complete (header fresh) = some (table fresh,[]) := by
    obtain ⟨⟨⟨ls,ds,left,right⟩,r⟩,code,eq⟩ := Option.map_eq_some_iff.mp (parsed fresh)
    change (ls,ds,r) = (widths fresh,[1],[]) at eq
    cases eq
    exact code
  obtain ⟨bs,cert,eq⟩ := header_iff.mp read
  rwa [eq,List.append_nil]

def book (fresh : Bool) : Model := ⟨table fresh,header fresh,valid fresh⟩

theorem layout (fresh : Bool) :
    (book fresh).fixed+size fresh = 232 ∧ (query fresh).work.cap = 1 ∧
    (query fresh).work.Full ∧ 0 < (query fresh).width := by
  unfold Work.Full
  cases fresh <;> decide +kernel

theorem charges (fresh : Bool) (z : Nat) :
    Reprice.fees (table fresh) z (.lit 0) = 1 ∧
    Reprice.fees (table fresh) z (.copy 1 10) = 9 := by
  have ok : (book fresh).enabled (.lit 0) ∧ (book fresh).enabled (.copy 1 10) := by
    cases fresh <;> decide +kernel
  have validLit : permitted fixedLL fixedD (some (.lit 0)) := by
    exact show (0 : UInt8).toNat < 288 by decide
  have validMatch : permitted fixedLL fixedD (some (.copy 1 10)) :=
    ⟨by decide,by decide,by decide,by decide,by change lengthSymbol 10 < 288;decide +kernel,
      by change Band.find 1 offsets < 32;decide +kernel⟩
  change Reprice.fees (book fresh).books z _ = _ ∧ Reprice.fees (book fresh).books z _ = _
  rw [Reprice.emits ((Model.permission validLit).mp ok.1),
    Reprice.emits ((Model.permission validMatch).mp ok.2)]
  cases fresh <;> decide +kernel

end RCompress.Deflate.Learned.Run
