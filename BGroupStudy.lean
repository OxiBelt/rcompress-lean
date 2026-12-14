import RCompress.Cost.GroupLimit

open RCompress Brotli Retention Resize Common
namespace BGroupStudy

structure Source where
  old : Nat
  sites : List Site
  name : String

def examples (d : Nat) : List Source :=
  let word (i t : Nat) := Site.mk (size i+t) (size i+d+1)
  [⟨10,[],"empty"⟩,⟨13,[⟨5000,5000⟩],"history"⟩,
    ⟨10,[⟨0,d/2⟩],"shared"⟩,⟨10,[word 10 d],"edge10"⟩,
    ⟨11,[word 11 d],"edge11"⟩,⟨10,[word 10 (d+1)],"rigid10"⟩,
    ⟨11,[word 11 (d+1)],"rigid11"⟩,⟨10,[word 10 1500,word 10 2000],"two"⟩]

def options (x : Source) (d c : Nat) :=
  (List.range' 10 4).filter fun j => x.sites.all fun s =>
    decide (address d (size x.old) s = address (d-c) (size j) s)

def oracle (x y : Source) (d : Nat) : List Nat × List Nat := Id.run do
  let mut sumMin := 2^65
  let mut peakMin := 2^65
  let mut sumCuts := []
  let mut peakCuts := []
  for t in [:d+1] do
    let c := d-t
    let before := sumMin
    let prior := peakMin
    let xs := options x d c
    let ys := options y d c
    for a in xs do
      for b in ys do
        sumMin := min sumMin (size a+size b)
        peakMin := min peakMin (max (size a) (size b))
    if sumMin < before then sumCuts := c :: sumCuts
    if peakMin < prior then peakCuts := c :: peakCuts
  return (sumCuts,peakCuts)

def report (d : Nat) (x y : Source) : IO Unit := do
  let clients := [Client.source x.old 13 d x.sites,Client.source y.old 13 d y.sites]
  let (expected,peak) := oracle x y d
  let sumCuts := Common.menu d clients .concurrent
  let peakCuts := Common.menu d clients .sequential
  unless expected == sumCuts && peak == peakCuts && !peakCuts.isEmpty do
    throw <| IO.userError s!"{d} {x.name} {y.name}"
  for c in sumCuts do
    let js := Common.select clients c
    IO.println s!"{d},{x.name},{y.name},{c},{d-c},{js[0]!},{js[1]!},{price clients .concurrent c},{price clients .sequential c},{peakCuts.contains c}"

end BGroupStudy

def main : IO Unit := do
  IO.println "dictionary,left,right,cut,kept,first,second,concurrent,peak,peak_efficient"
  for d in [0,1024,2048,3072,4096] do
    for a in BGroupStudy.examples d do
      for b in BGroupStudy.examples d do
        BGroupStudy.report d a b
