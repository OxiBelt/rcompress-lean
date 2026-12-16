import RCompress.Algorithms.Waves.BlankRanges

open RCompress.LZ.Wave.Local.Skip

def main : IO Unit := do
  IO.println "slots,blank,old_width,new_width,scalar_mark_updates,bulk_mark_updates"
  for w in [0,1,3,7,16,64,97,257,258] do
    let mut q : Cache Nat := Cache.init w
    for i in [:2*w+1] do
      q := q.put i (if i%7 = 1 then [] else [i])
    for n in [0,1,2,3,17,65,w-1,w,w+1,517] do
      let mut old := q
      for i in [:n] do old := old.put (2*w+1+i) []
      let now := q.blank n
      unless old == now && now.rows == q.rows && now.marks < 2^w &&
          (q.blank (n/2)).blank (n-n/2) == now do throw <| IO.userError "shift"
      let size (x : Nat) := if x = 0 then 0 else x.log2+1
      IO.println s!"{w},{n},{size q.marks},{size now.marks},{n},1"
