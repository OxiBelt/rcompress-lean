import RCompress.Formats.Deflate.Learned.LearnedBitmap

open RCompress LZ Deflate Deflate.Learned

def main : IO Unit := do
  IO.println "size,book,depth,slots,live_slots,mask_width,rows"
  let h : Bytes := [0,1,0,1,0,0]
  let models := [trained [],trained [.lit 0,.lit 1,.copy 1 3,.copy 2 4],Learned.dense]
  for (b,k) in models.zipIdx do
    for n in [0,1,4,9,13,19,257,258,259,517] do
      let v := (List.range n).map fun i => UInt8.ofNat (i/4%2)
      let d := if n ≤ 19 then 8 else 0
      let r : Learned.Request := ⟨h,v,17,d,4,16⟩
      let rate := Quote.reader b .paired
      let q := Quote.scan r rate n
      let got := Quote.masked b .paired r
      let limit := Quote.horizon r
      let mut live := 0
      for i in [1:limit+1] do
        unless q.live i == !(q.rows.read [] i).isEmpty do throw <| IO.userError "suffix"
        if q.live i then live := live+1
      unless got == Quote.fused b .paired r && q.rows.slots.size == limit do
        throw <| IO.userError "cache"
      let width := if q.marks = 0 then 0 else q.marks.log2+1
      IO.println s!"{n},{k},{d},{limit},{live},{width},{got.length}"
