import RCompress.Formats.Deflate.Learned.LearnedIssueGap

namespace RCompress.Deflate.Learned.Seven
open LZ Wave Wave.Joint RCompress.Wire RCompress.Deflate.Dynamic

def ll := (3 :: List.replicate 11 0) ++ [3,3] ++ List.replicate 242 0 ++ [3,1]
def table : Books := ⟨ll,[1],by decide +kernel,by decide +kernel⟩
def head := low 134 12100294384316168767584155545500331064321

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem parsed : (readHeader .complete head).map (fun (b,r) => (b.literals,b.distances,r)) = some (ll,[1],[]) := by
  decide +kernel

theorem valid : HeaderSpec .complete table head := by
  have body := parsed
  have read : readHeader .complete head = some (table,[]) := by
    obtain ⟨⟨⟨ls,ds,left,right⟩,r⟩,code,eq⟩ := Option.map_eq_some_iff.mp body
    change (ls,ds,r) = (ll,[1],[]) at eq
    cases eq
    exact code
  obtain ⟨bs,cert,eq⟩ := header_iff.mp read
  rwa [eq,List.append_nil]

def studyBook : Model := ⟨table,head,valid⟩
def request := JointFixed.Request.full [] [0,0,0,0] 7 4 8
def compressed := [Token.lit 0,.copy 1 3]
def plain := List.replicate 4 (Token.lit 0)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem prices : studyBook.bitCount compressed = 145 ∧ studyBook.bitCount plain = 152 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem product_size : (product studyBook request).length = 22 ∧
    oracle studyBook request = [(152,1),(145,2)] := by decide +kernel

def common : Bytes := [13,224,37,217,182,109,219,182,109,207,138,231,185,110,255,121,28]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem streams :
    studyBook.raw compressed = common ++ [195,1] ∧
    studyBook.raw plain = common ++ [147,228] := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem aligned : byteOracle studyBook request = [(19,1)] := by decide +kernel

theorem trade (q : Price) :
    Project.Minimal (BitPrice studyBook request request.work.domain) q ↔
    q = (152,1) ∨ q = (145,2) := by
  rw [← reference,product_size.2]
  simp

theorem rounded_trade (q : Price) :
    Project.Minimal (BytePrice studyBook request request.work.domain) q ↔ q = (19,1) := by
  rw [← oracle_byte,aligned,List.mem_singleton]

theorem ceiling {p q : Price} (same : (roundPrice p).1 = (roundPrice q).1) :
    q.1-p.1 ≤ 7 := by
  change (p.1+7)/8 = (q.1+7)/8 at same
  omega

theorem tight :
    ∃ p q, Project.Minimal (BitPrice studyBook request request.work.domain) p ∧
      Project.Minimal (BitPrice studyBook request request.work.domain) q ∧
      (roundPrice p).1 = (roundPrice q).1 ∧ q.1-p.1 = 7 ∧ q.2 < p.2 ∧
      ¬Project.Minimal (BytePrice studyBook request request.work.domain) (roundPrice p) := by
  refine ⟨(145,2),(152,1),(trade _).mpr (.inr rfl),(trade _).mpr (.inl rfl),
    rfl,rfl,by decide,?_⟩
  intro wrong
  have eq := congrArg Prod.snd ((rounded_trade _).mp wrong)
  contradiction

end RCompress.Deflate.Learned.Seven
