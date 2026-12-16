import RCompress.Formats.Deflate.Learned.LearnedBytes

namespace RCompress.Deflate.Learned.Round
open LZ Wave Wave.Joint RCompress.Wire RCompress.Deflate.Dynamic

def ll := (2 :: List.replicate 255 0) ++ [2,1]
def table : Books := ⟨ll,[1],by decide +kernel,by decide +kernel⟩
def head := low 113 5768602344820899574141371287911425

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
theorem prices : studyBook.bitCount compressed = 122 ∧ studyBook.bitCount plain = 126 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem product_size : (product studyBook request).length = 22 ∧
    oracle studyBook request = [(126,1),(122,2)] := by decide +kernel

def common : Bytes := [13,224,37,217,182,109,219,182,109,79,169,251,79,227]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem streams :
    studyBook.raw compressed = common ++ [24,3] ∧
    studyBook.raw plain = common ++ [88,53] := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem aligned : byteOracle studyBook request = [(16,1)] := by decide +kernel

theorem trade (q : Price) :
    Project.Minimal (BitPrice studyBook request request.work.domain) q ↔
    q = (126,1) ∨ q = (122,2) := by
  rw [← reference,product_size.2]
  simp

theorem rounded_trade (q : Price) :
    Project.Minimal (BytePrice studyBook request request.work.domain) q ↔ q = (16,1) := by
  rw [← oracle_byte,aligned,List.mem_singleton]

end RCompress.Deflate.Learned.Round
