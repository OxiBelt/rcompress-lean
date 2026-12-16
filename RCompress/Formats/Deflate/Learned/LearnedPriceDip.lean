import RCompress.Formats.Deflate.Learned.LearnedUnsupportedOrder

namespace RCompress.Deflate.Learned.Skyline.FarChoice
open LZ Wave Wave.Joint RCompress.Wire RCompress.Deflate.Dynamic

def ll := [6,6] ++ List.replicate 22 5 ++ List.replicate 232 0 ++ [5,0,2]
def table : Books := ⟨ll,[2,2,1],by decide +kernel,by decide +kernel⟩
def head := low 157 67771096934195027948570522738813557711928114242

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
def request := JointFixed.Request.full [0,0,0] [0,0,0,0] 7 2 3


def limited :=
  ((paths studyBook request).filter (fun ts => ts != [.copy 3 4])).flatMap fun ts =>
    (Rebase.routes 3 ts [Direct.mode 2]).map (fun us => ((studyBook.raw ts).length,us.length))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem smaller :
    oracle studyBook request = [(168,2)] ∧ byteOracle studyBook request = [(21,2)] ∧
    Joint.Oracle.pareto limited = [(22,2)] := by decide +kernel

theorem lower : Beats table 2 3 2 ∧ ¬ Beats table 2 2 3 ∧
    fee table 3 < fee table 2 := by decide +kernel

end RCompress.Deflate.Learned.Skyline.FarChoice
