import RCompress.Formats.Zstd.HttpPass
import RCompress.Formats.Zstd.MoveChoice
import RCompress.Cost.ZstdExtremal

namespace RCompress.Zstd.Retarget.Boundary

/-- 64 nonterminal RLE blocks regenerate exactly 8 MiB. The last
    block has no literals, one sequence with predefined tables and
    match length three. Its low offset bits are three or four. -/
def last (dictionary : Bool) : Block :=
  ⟨true,2,9,[0,1,0,if dictionary then 4 else 3,0,0,32,1,1]⟩

def seed : Bytes := [97,98,99,100,101,102,103,104]

def policy (dictionary : Bool) : Policy :=
  { maxWindow := 9437184
    dictionary := fun _ => if dictionary then some ⟨0,seed,noTracks⟩ else none }

def source (dictionary : Bool) :=
  let head := { plainHeader with wd := 105 }
  head.bytes ++ Expansion.encoded
    (List.replicate 64 (Expansion.fill false) ++ [last dictionary])

def inspectAt (dictionary : Bool) (rule : Option WindowRule) :=
  (Dispatch.checked (policy dictionary) (internet rule) (httpMax+3)
    (source dictionary)).map (fun a => (a.request.need,a.request.count))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem readings :
    inspectAt false (some .rfc) = some (httpMax+1,httpMax+3) ∧
    inspectAt false (some .inclusive) = some (httpMax,httpMax+3) ∧
    inspectAt false none = some (httpMax+1,httpMax+3) ∧
    inspectAt true (some .rfc) = some (httpMax,httpMax+3) ∧
    inspectAt true (some .inclusive) = some (httpMax+1,httpMax+3) ∧
    inspectAt true none = some (httpMax+1,httpMax+3) := by
  decide +kernel

end RCompress.Zstd.Retarget.Boundary
