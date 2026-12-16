import RCompress.Formats.Deflate.Learned.LearnedProfiles

open RCompress LZ Wave Wave.Joint Deflate Deflate.Learned

def main : IO Unit := do
  IO.println "w,limit,edges,copies,enabled,required"
  for w in [1,4,16,64,8193,8194] do
    let r := Skyline.request w
    let a := r.work.restricted
    let es := a.edges r.history.length
    let copies := es.filterMap Skyline.rootKeys
    let enabled := (es.filter Extreme.model.enabled).filterMap Skyline.rootKeys
    let kept := Skyline.keep Extreme.book w enabled
    unless copies.length == w && kept.length == Skyline.slots w &&
        (Skyline.choices w).all enabled.contains do throw <| IO.userError "graph"
    IO.println s!"{w},{Skyline.slots w},{es.length},{copies.length},{enabled.length},{kept.length}"
