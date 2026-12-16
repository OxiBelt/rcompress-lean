import RCompress.Formats.Deflate.Learned.LearnedReplace
import RCompress.Formats.Deflate.Learned.LearnedBytes

namespace RCompress.Deflate.Learned.Skyline.Unsaturated
open LZ Wave Wave.Joint RCompress.Wire RCompress.Deflate.Dynamic

def ll := (2 :: List.replicate 255 0) ++ [2,0,1]
def table : Books := ⟨ll,[2,2,1],by decide +kernel,by decide +kernel⟩
def head := low 127 63114162039206938454528576370674056258

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem parsed : (readHeader .complete head).map (fun (b,r) => (b.literals,b.distances,r)) = some (ll,[2,2,1],[]) := by
  decide +kernel

theorem valid : HeaderSpec .complete table head := by
  have body := parsed
  have read : readHeader .complete head = some (table,[]) := by
    obtain ⟨⟨⟨ls,ds,left,right⟩,r⟩,code,eq⟩ := Option.map_eq_some_iff.mp body
    change (ls,ds,r) = (ll,[2,2,1],[]) at eq
    cases eq
    exact code
  obtain ⟨bs,cert,eq⟩ := header_iff.mp read
  rwa [eq,List.append_nil]

def studyBook : Model := ⟨table,head,valid⟩
def request := JointFixed.Request.full [0,0,0] [0,0,0,0] 7 4 4

/-- Deliberately unsound when capacity is below saturation. -/
def keep : List Token → Bool
  | [.copy d 4] =>
    ![1,2,3].any (fun e => decide (Beats table 4 e d ∧ ¬Beats table 4 d e))
  | _ => true

def rejectedProduct :=
  ((paths studyBook request).filter keep).flatMap fun ts =>
    (Rebase.routes 4 ts [Direct.mode 4]).map (fun us => (studyBook.bitCount ts,us.length))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem group : paths studyBook request = [
    [.lit 0,.lit 0,.lit 0,.lit 0],[.copy 1 4],[.copy 2 4],[.copy 3 4]] ∧
    (paths studyBook request).filter keep =
      [[.lit 0,.lit 0,.lit 0,.lit 0],[.copy 3 4]] := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem loss : oracle studyBook request = [(135,1),(134,2)] ∧
    Joint.Oracle.pareto rejectedProduct = [(140,1),(134,2)] ∧
    byteOracle studyBook request = [(17,1)] ∧
    Joint.Oracle.pareto (rejectedProduct.map roundPrice) = [(18,1),(17,2)] := by
  decide +kernel

theorem gap :
    Project.Minimal (BytePrice studyBook request request.work.domain) (17,1) ∧
    (17,1) ∉ Joint.Oracle.pareto (rejectedProduct.map roundPrice) := by
  rw [← oracle_byte,loss.2.2.1,loss.2.2.2]
  decide

theorem cause : Beats table 4 3 1 ∧
    ¬Replaces (studyBook.tariff request) 4 4 (.copy 3 4) (.copy 1 4) := by
  refine ⟨by decide +kernel,?_⟩
  intro ok
  have check := ((match_iff (by decide : 0 < 4) (by decide : 0 < 4)
    (by decide : 0 < 3) (by decide : 0 < 1)).mp ok).2
  exact (show ¬Direct.Shape.check 4 4 4 3 1 by decide +kernel) check

end RCompress.Deflate.Learned.Skyline.Unsaturated
