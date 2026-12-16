import RCompress.Formats.Deflate.Learned.LearnedGeometry

open RCompress LZ Deflate Deflate.Learned

def main : IO Unit := do
  IO.println "width,history,physical,live,representatives,symbols,coverage"
  for w in [1,2,3,4,8,16,32,64,128,1024,6144,8193,8194,16384,16385] do
    let h := Skyline.history w
    let bytes := (h++Skyline.target).toArray
    let mut ds : List Nat := []
    for d in [1:h.length+1] do
      let legal := (List.range 3).all (fun i => bytes[h.length-d+i]? == some 0)
      unless legal == (d < w || d == Skyline.anchor) do throw <| IO.userError "history"
      if legal then ds := d::ds
    let eligible := ds.filter (fun d => decide (Skyline.Live Extreme.book d))
    let kept := Skyline.keep Extreme.book w eligible
    let sym := (kept.map symbol).eraseDups
    let wanted := Skyline.choices w
    let covered := wanted.countP fun d =>
      kept.any fun j => decide (Skyline.Beats Extreme.book w j d)
    unless kept.length == Skyline.slots w && covered == wanted.length && ds.length == w do
      throw <| IO.userError "sharp"
    IO.println s!"{w},{h.length},{ds.length},{eligible.length},{kept.length},{sym.length},{covered}"
