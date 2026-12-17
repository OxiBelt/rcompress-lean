import RCompress.Formats.Shared.Search.DirectorySize

namespace Experiments.LWTightStudy

open RCompress Brotli Brotli.Scalars Shared Shared.Search

def run : IO Unit := do
  IO.println "rows,ceiling,consecutive,stride128,stride2048,repeated,rawWrites"
  for n in [:256] do
    let base := consecutive n
    let count := fun stride =>
      (ranks (base.map fun (p,i) =>
        (⟨p.val*stride%65536,Nat.mod_lt _ (by decide)⟩,i))).size
    let full := (ranks base).size
    let a := count 128
    let b := count 2048
    let c := count 0
    unless full == slots n && (n == 0 || c == 4) && c ≤ b && b ≤ a &&
      a ≤ full && full ≤ 639 do throw <| IO.userError "envelope"
    IO.println s!"{n},{slots n},{full},{a},{b},{c},{4*n}"

end Experiments.LWTightStudy
