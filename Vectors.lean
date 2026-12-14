import RCompress.StudyBase

/-! Small-fixture bridge only. Read bytes from stdin, write bytes to stdout.
    An unsupported stream or exhausted bound fails without returning data. -/
open RCompress

def runVector (args : List String) (xs : Bytes) : Option Bytes := do
  match args with
  | ["unzstd", limit] => Zstd.decode Zstd.http (← limit.toNat?) xs
  | ["unzstd-ring", limit] => Zstd.SplitReplay.decode Zstd.http (← limit.toNat?) xs
  | ["unzstd-ring-inclusive", limit] =>
    Zstd.SplitReplay.decode {Zstd.http with rule := .inclusive} (← limit.toNat?) xs
  | ["unzstd-inclusive", limit] =>
    Zstd.decode {Zstd.http with rule := .inclusive} (← limit.toNat?) xs
  | ["zstd-estimate",mode,width,depth,matchLimit] =>
    let b ← width.toNat?
    let src := Zstd.Estimate.source (← matchLimit.toNat?) (min 65536 (Zstd.Group.width b)) (← depth.toNat?)
    let algo ← match mode with
      | "direct" => some (Zstd.Group.engine src false)
      | "priced" => some (Zstd.Group.masked true src)
      | _ => none
    some (Zstd.Group.frame algo b xs)
  | ["zstd-staged",mode,width,depth,literalLimit,matchLimit] =>
    let b ← width.toNat?
    let k ← matchLimit.toNat?
    let slots := min 65536 (Zstd.Group.width b)
    let d ← depth.toNat?
    let src ← if literalLimit == "auto" then some (Zstd.BitPath.Stage.guided k slots d)
      else literalLimit.toNat?.map fun l => Zstd.BitPath.Stage.source l k slots d
    let algo ← match mode with
      | "direct" => some (Zstd.Group.engine src false)
      | "priced" => some (Zstd.Group.masked true src)
      | _ => none
    some (Zstd.Group.frame algo b xs)
  | ["zstd-exact",mode,width,depth,literalLimit,matchLimit] =>
    let b ← width.toNat?
    let k ← matchLimit.toNat?
    let slots := min 65536 (Zstd.Group.width b)
    let d ← depth.toNat?
    let src ← if literalLimit == "auto" then some (Zstd.BitPath.guided k slots d)
      else literalLimit.toNat?.map fun l => Zstd.BitPath.source l k slots d
    let algo ← match mode with
      | "direct" => some (Zstd.Group.engine src false)
      | "priced" => some (Zstd.Group.masked true src)
      | _ => none
    some (Zstd.Group.frame algo b xs)
  | ["zstd-cut",kind,variant] =>
    let k ← match kind with
      | "a" => some Experiments.ThreeWinners.Case.a
      | "b" => some Experiments.ThreeWinners.Case.b
      | "c" => some Experiments.ThreeWinners.Case.c
      | _ => none
    if variant == "source" then some k.source
    else
      let l ← variant.toNat?
      if l ∈ Experiments.ThreeWinners.variants then some (Experiments.ThreeWinners.wire k l)
      else none
  | ["zstd-max","direct"] => some (Experiments.MaxSequences.frame false 43690)
  | ["zstd-max","priced"] => some (Experiments.MaxSequences.frame true 43690)
  | ["zstd-max","source"] => some (Experiments.MaxSequences.source 43690)
  | ["zstd-screen",mode,width,depth] =>
    let b ← width.toNat?
    let d ← depth.toNat?
    let slots := min 65536 (Zstd.Group.width b)
    let plain := Zstd.Preview.Tree.leaf (Zstd.Group.greedy slots d)
    let path := Zstd.Preview.Tree.leaf (Zstd.Estimate.source 258 slots d)
    let plan ← match mode with
      | "priced" => some plain
      | "dp" => some path
      | "portfolio" => some (Zstd.Preview.Tree.pair path plain)
      | _ => none
    some (Zstd.Preview.guardedFrame plan b xs)
  | ["zstd-preview",mode,width,depth] =>
    let b ← width.toNat?
    let d ← depth.toNat?
    let slots := min 65536 (Zstd.Group.width b)
    let plain := Zstd.Preview.scheme (Zstd.Group.greedy slots d)
    let path := Zstd.Preview.scheme (Zstd.Estimate.source 258 slots d)
    let plan ← match mode with
      | "priced" => some plain
      | "dp" => some path
      | "portfolio" => some (Zstd.Preview.combine path plain)
      | _ => none
    some (Zstd.Preview.frame plan b xs)
  | ["zstd-schedule",parser,mode,width,depth] =>
    let b ← width.toNat?
    let d ← depth.toNat?
    let src ← match parser with
      | "identity" => some Zstd.Group.identity
      | "greedy" => some (Zstd.Group.greedy (min 65536 (Zstd.Group.width b)) d)
      | "dp" => some (Zstd.Estimate.source 258 (min 65536 (Zstd.Group.width b)) d)
      | _ => none
    if mode == "accelerated" then return Zstd.Schedule.global src b xs
    if mode == "guarded" then return (Zstd.Schedule.guarded src b xs).1
    let lib ← match mode with
      | "trained" => some Zstd.Schedule.trained
      | "pair" | "local" => some Zstd.Schedule.pair
      | "global" => some (Zstd.Schedule.augmented xs)
      | _ => none
    if mode == "local" then
      let rows := Zstd.Schedule.prepare lib src b xs
      some (Zstd.Schedule.render (Retention.quick rows none))
    else some (Zstd.Schedule.frame lib src b xs)
  | ["zstd-code",mode,width,depth] =>
    let b ← width.toNat?
    let d ← depth.toNat?
    let src := Zstd.Group.greedy (min 65536 (Zstd.Group.width b)) d
    let e ← match mode with
      | "direct" => some (Zstd.Group.engine src false)
      | "priced" => some (Zstd.Group.engine src true)
      | "routed" => some (Zstd.Group.routed src)
      | "mask" => some (Zstd.Group.masked false src)
      | "slots" => some (Zstd.Group.masked true src)
      | "trees" => some (Zstd.Group.withTrees Zstd.Literals.trained src)
      | "pruned" => some (Zstd.Group.withTrees Zstd.FSE.Sparse.Frontier.scheme src)
      | "pruned-only" =>
        some (Zstd.Group.withTrees Zstd.FSE.Sparse.Frontier.scheme Zstd.Group.identity)
      | "pruned-dp" =>
        some (Zstd.Group.withTrees Zstd.FSE.Sparse.Frontier.scheme
          (Zstd.Estimate.source 258 (min 65536 (Zstd.Group.width b)) d))
      | "sparse" => some (Zstd.Group.withTrees (Zstd.FSE.Sparse.scheme true) src)
      | "sparse-near" => some (Zstd.Group.withTrees (Zstd.FSE.Sparse.scheme false) src)
      | "sparse-only" => some (Zstd.Group.withTrees (Zstd.FSE.Sparse.scheme true) Zstd.Group.identity)
      | "sparse-dp" => some (Zstd.Group.withTrees (Zstd.FSE.Sparse.scheme true)
          (Zstd.Estimate.source 258 (min 65536 (Zstd.Group.width b)) d))
      | "forward" => some (Zstd.Group.withTrees Zstd.Huffman.Forward.scheme src)
      | "forward-only" =>
        some (Zstd.Group.withTrees Zstd.Huffman.Forward.scheme Zstd.Group.identity)
      | "forward-dp" =>
        some (Zstd.Group.withTrees Zstd.Huffman.Forward.scheme
          (Zstd.Estimate.source 258 (min 65536 (Zstd.Group.width b)) d))
      | "exchange" => some (Zstd.Group.withTrees Zstd.Huffman.Exchange.guarded src)
      | "exchange-only" =>
        some (Zstd.Group.withTrees Zstd.Huffman.Exchange.guarded Zstd.Group.identity)
      | "trees-only" => some (Zstd.Group.withTrees Zstd.Literals.trained Zstd.Group.identity)
      | "trees-dp" =>
        some (Zstd.Group.withTrees Zstd.Literals.trained
          (Zstd.Estimate.source 258 (min 65536 (Zstd.Group.width b)) d))
      | "dp" | "dp-direct" | "portfolio" | "dp-all" =>
        let fee := Zstd.Estimate.source (if mode == "dp-all" then 131072 else 258)
          (min 65536 (Zstd.Group.width b)) d
        let proposal := Zstd.Group.masked true fee
        if mode == "dp-direct" then some (Zstd.Group.engine fee false)
        else if mode == "portfolio" then some (Zstd.Group.portfolio proposal (Zstd.Group.masked true src))
        else some proposal
      | _ => none
    some (Zstd.Group.frame e b xs)
  | ["zstd-plain"] => some (Zstd.encodePlain xs)
  | ["unzstd-plain", limit] => Zstd.decodePlain Zstd.httpMax (← limit.toNat?) xs
  | ["weights", mode, lanes] =>
    if mode ∈ ["direct","fse"] ∧ lanes ∈ ["one","four"] then
      Experiments.Weights.demo (mode == "direct") (lanes == "four") else none
  | ["repeat-old"] => Experiments.OffsetWire.frame 12 false
  | ["repeat-new"] => Experiments.OffsetWire.frame 12 true
  | ["repeat-source"] => (Experiments.OffsetWire.output 12 false).map Prod.fst
  | ["header",variant,depth] =>
    let p := Deflate.Training.shortest 65536 (← depth.toNat?)
    let ts := p.tokens [] xs
    let coder ← match variant with
      | "base" => some Deflate.Describe.baseline
      | "runs" => some Deflate.Describe.standard
      | "joint" => some Deflate.Describe.Joint.coder
      | "curves" => some Deflate.Describe.Zeros.coder
      | "refit" => some (Deflate.Describe.Refit.coder false 8)
      | "multi" => some (Deflate.Describe.Refit.coder true 8)
      | "probe" => some (Deflate.Describe.Refit.enhanced 8)
      | _ => none
    some (Deflate.Describe.raw coder ts)
  | ["large-header","32"] => some (Deflate.Live.Large.block true)
  | ["large-header","30"] => some (Deflate.Live.Large.block false)
  | ["peak-packet",length] => some (Deflate.Streaming.Peak.raw (← length.toNat?))
  | ["inflate-live",cap,limit] =>
    Deflate.Live.decode (← cap.toNat?) (← limit.toNat?) xs
  | ["distribution",name] => Experiments.Shifts.generated name
  | ["phase","input"] => some Deflate.Split.Trap.input
  | ["phase","stored"] => some (Deflate.Split.serialize
      (Deflate.Split.Trap.option (.plain Deflate.Split.Trap.mid)))
  | ["phase","fixed"] => some (Deflate.Split.serialize
      (Deflate.Split.Trap.option (Deflate.Split.Trap.literal Deflate.Split.Trap.mid)))
  | ["shared-cuts",mode,format,width,span,depth] =>
    let d ← depth.toNat?
    let w ← width.toNat?
    let k ← span.toNat?
    let actions : List Deflate.Reprice.Policy ← match mode with
      | "base" => some []
      | "strict" => some [.strict]
      | "mixed" => some [.explore 8,.strict,.strict]
      | _ => none
    match format with
    | "deflate" => some (Deflate.Split.Shared.compress 65536 d w k actions [] xs)
    | "gzip" => some (Deflate.Split.Shared.gzip 65536 d w k actions xs)
    | "zlib" => some (Deflate.Split.Shared.zlib 65536 d w k actions none xs)
    | _ => none
  | ["blocks",mode,format,width,span,depth] =>
    let d ← depth.toNat?
    let w ← width.toNat?
    let k ← span.toNat?
    let m ← match mode with
      | "greedy" => some (Deflate.Split.once (Deflate.Training.greedy 65536 d) Deflate.Reprice.coder)
      | "base" => some (Deflate.Split.learned 65536 d [])
      | "strict" => some (Deflate.Split.learned 65536 d [.strict])
      | "mixed" => some (Deflate.Split.learned 65536 d [.explore 8,.strict,.strict])
      | _ => none
    match format with
    | "deflate" => some (Deflate.Split.compress m w k [] xs)
    | "gzip" => some (Deflate.Split.gzip m w k xs)
    | "zlib" => some (Deflate.Split.zlib m w k none xs)
    | _ => none
  | ["range",mode,depth,width] =>
    let w ← width.toNat?
    let d ← depth.toNat?
    match mode with
    | "fixed" => some (Deflate.Reprice.Range.fixedRaw 65536 d w [] xs)
    | "demand-fixed" => some (Deflate.Reprice.Range.fixedRaw 65536 d w [] xs .demand)
    | "demand-mixed" => some (Deflate.Reprice.Range.compress 65536 d w [.explore 8,.strict,.strict] [] xs .demand)
    | "mixed" => some (Deflate.Reprice.Range.compress 65536 d w [.explore 8,.strict,.strict] [] xs)
    | _ => none
  | ["fee-order",mode,depth] =>
    let method : Deflate.Reprice.Method ← match mode with
      | "eager" => some .eager
      | "deferred" => some .deferred
      | "guided" => some .guided
      | _ => none
    some (method.compress 65536 (← depth.toNat?) [.explore 8,.strict,.strict] [] xs)
  | ["reprice",mode,depth] =>
    let d ← depth.toNat?
    let actions : List Deflate.Reprice.Policy ← match mode with
      | "seed" => some []
      | "strict" => some [.strict]
      | "strict3" => some (List.replicate 3 .strict)
      | "explore" => some [.explore 8]
      | "mixed" | "best" | "gzip" | "zlib" => some [.explore 8,.strict,.strict]
      | _ => none
    match mode with
    | "best" => some (Deflate.Reprice.compress 65536 d actions [] xs)
    | "gzip" => some (Deflate.Reprice.gzip 65536 d actions xs)
    | "zlib" => some (Deflate.Reprice.zlib 65536 d actions none xs)
    | _ => some (Deflate.Reprice.raw 65536 d actions [] xs)
  | ["trained",format,depth] =>
    let p := Deflate.Training.shortest 65536 (← depth.toNat?)
    match format with
    | "deflate" => some (Deflate.Training.compress p [] xs)
    | "gzip" => some (Deflate.Training.gzip p xs)
    | "zlib" => some (Deflate.Training.zlib p none xs)
    | _ => none
  | ["dynamic-learn",mode,depth] =>
    let d ← depth.toNat?
    let ts ← match mode with
      | "greedy" => some (LZ.Graph.encode Deflate.limits 65536 d [] xs)
      | "dp" => some (Deflate.Shortest.tokens (Deflate.Shortest.fast [] xs 65536 d))
      | "literals" => some (xs.map LZ.Token.lit)
      | _ => none
    some (Deflate.Training.raw ts)
  | ["dynamic-encode"] =>
    let ts := LZ.greedy Deflate.limits [] xs
    let b := Deflate.Dynamic.dense
    some (Wire.pack (Wire.low 3 5 ++ Deflate.Dynamic.denseHeader ++ Deflate.body b.ll b.dd ts))
  | ["cross-empty"] => some Experiments.Headers.emptyBlock
  | ["dp-runs", slots] => some (Deflate.Shortest.runs (← slots.toNat?) xs)
  | ["dp-change", slots] => some (Deflate.Shortest.adaptive (← slots.toNat?) xs)
  | ["dp-fixed", depth] => some (Deflate.Shortest.compress 65536 (← depth.toNat?) xs)
  | ["dp-reference", depth] => some (Deflate.Shortest.encode 65536 (← depth.toNat?) xs)
  | ["indexed-fixed", depth] => some (Deflate.Packed.indexed 65536 (← depth.toNat?) [] xs)
  | ["indexed-best", depth] => some (Deflate.Packed.tuned 65536 (← depth.toNat?) xs)
  | ["indexed-gzip", depth] => some (Deflate.Packed.gzip 65536 (← depth.toNat?) xs)
  | ["indexed-zlib", depth] => some (Deflate.Packed.zlib 65536 (← depth.toNat?) none xs)
  | ["fixed-encode"] => some (Deflate.greedyFixed [] xs)
  | ["fixed-optimal"] =>
    if xs.length ≤ 12 then some (Deflate.optimalFixed [] xs) else none
  | ["mixed-blocks"] => some Experiments.MixedBlocks.raw
  | ["stored"] => some (Deflate.store xs)
  | ["br-best"] => some (Brotli.Uniform.choose Brotli.Uniform.Tile.shortest xs)
  | ["br-tile", val, count] =>
    let b ← val.toNat?
    let n ← count.toNat?
    if b < 256 ∧ 0 < n ∧ n ≤ 16777216 then
      some (Brotli.Uniform.Tile.shortest (UInt8.ofNat b) n)
    else none
  | ["unbr-fast", limit] => Brotli.Uniform.fast (← Brotli.standard) (← limit.toNat?) xs
  | ["box-cut", target, total] =>
    let i ← target.toNat?
    let n ← total.toNat?
    if i ≤ n ∧ n < 2^63 ∧ xs.length+12 < 2^63 then
      let s ← Brotli.standard
      let out ← Brotli.Resume.incremental s.context (Brotli.ordinary s) false 0 n xs
      if out.length = n then some (Container.Two.encode s {} xs i n) else none
    else none
  | ["box-best"] =>
    if xs.length + 3 < 2^63 then some (Container.Store.encode {} xs) else none
  | ["box-repeat", count] =>
    let n ← count.toNat?
    if 0 < xs.length ∧ xs.length ≤ 16777200 ∧ 2 ≤ n ∧ n ≤ 16777216 then
      some (Experiments.Box.rawRepeat xs n)
    else none
  | ["box-annotated"] =>
    let exampleKey := Highway.packet ((List.range 32).map UInt8.ofNat)
    some (Container.Builder.emit {} (Experiments.Box.annotated exampleKey))
  | ["unbox", limit] =>
    let [result] ← Container.unpack {} (← Brotli.standard) (← limit.toNat?) xs | none
    some result
  | ["unbox-example", limit] =>
    let exampleKey := Highway.packet ((List.range 32).map UInt8.ofNat)
    let [result] ← Container.unpack {key := some exampleKey} (← Brotli.standard) (← limit.toNat?) xs
      | none
    some result
  | ["box-store"] =>
    if xs.length + 3 < 2^63 then some (Container.Store.compact {} xs) else none
  | ["box-indexed"] =>
    if xs.length + 54 < 2^63 then some (Container.Store.complete {} xs) else none
  | ["br-passes",limit] =>
    Brotli.Encode.compress (Brotli.Encode.greedy 22 4 65536 8)
      (Brotli.Encode.Optimal.iterate .sweep (← limit.toNat?)
        (Brotli.Encode.trainedWith .sweep (Brotli.Encode.recentPolicy 22 {}))) xs
  | ["br-tickets",floor] =>
    Brotli.Encode.compress (Brotli.Encode.greedy 22 4 65536 8)
      (Brotli.Encode.Optimal.pipeline (Brotli.Encode.Optimal.Burst.Columns.accelerated (← floor.toNat?))
        (Brotli.Encode.trainedWith .sweep (Brotli.Encode.recentPolicy 22 {}))) xs
  | ["br-bursts",floor] =>
    Brotli.Encode.compress (Brotli.Encode.greedy 22 4 65536 8)
      (Brotli.Encode.Optimal.pipeline (Brotli.Encode.Optimal.Burst.engine (← floor.toNat?))
        (Brotli.Encode.trainedWith .sweep (Brotli.Encode.recentPolicy 22 {}))) xs
  | ["br-regions"] =>
    Brotli.Encode.compress (Brotli.Encode.greedy 22 4 65536 8)
      (Brotli.Encode.Optimal.pipeline Brotli.Encode.Optimal.regions
        (Brotli.Encode.trainedWith .sweep (Brotli.Encode.recentPolicy 22 {}))) xs
  | ["br-frozen"] =>
    Brotli.Encode.compress (Brotli.Encode.greedy 22 4 65536 8)
      (Brotli.Encode.Optimal.improve
        (Brotli.Encode.trainedWith .sweep (Brotli.Encode.recentPolicy 22 {}))) xs
  | ["br-recent"] =>
    Brotli.Encode.compress (Brotli.Encode.greedy 22 4 65536 8)
      (Brotli.Encode.trainedWith .sweep (Brotli.Encode.recentPolicy 22 {})) xs
  | ["br-lz"] =>
    Brotli.Encode.compress (Brotli.Encode.greedy 22 4 65536 8)
      (Brotli.Encode.baseline 22 .payload {}) xs
  | ["br-lz-auto"] =>
    some (Brotli.Encode.adaptive (Brotli.Encode.greedy 22 4 65536 8)
      (Brotli.Encode.baseline 22 .sweep {}) xs)
  | ["br-dual",limit] =>
    some (Brotli.Write.Train.Prune.encode .target (← limit.toNat?) xs)
  | ["br-gaps",limit] =>
    some (Brotli.Write.Train.Extension.encode (← limit.toNat?) xs)
  | ["br-learn"] =>
    if Brotli.Write.fits xs then some (Brotli.Write.Train.writeBlock .payload xs) else none
  | ["br-depth"] =>
    if Brotli.Write.fits xs then some (Brotli.Write.Train.writeBlock .sweep xs) else none
  | ["br-adaptive"] => some (Brotli.Write.Train.adaptive xs)
  | ["br-flat"] =>
    if Brotli.Write.fits xs then some (Brotli.Write.Flat.run xs) else none
  | ["br-flat-auto"] => some (Brotli.Write.Flat.storedOrFlat xs)
  | ["br-store"] => some (Brotli.directStore xs)
  | ["br"] => some (Brotli.Uniform.choose Brotli.Uniform.fill xs)
  | ["br-fill", val, count] =>
    let b ← val.toNat?
    let n ← count.toNat?
    if b < 256 ∧ 0 < n ∧ n ≤ 16777216 then some (Brotli.Uniform.fill (UInt8.ofNat b) n)
    else none
  | ["br-cross-vector"] => some (Experiments.SharedVectors.cross 5)
  | ["br-cross-control"] => some (Experiments.SharedVectors.cross 7)
  | ["br-custom-dictionary"] => some Experiments.SharedVectors.custom.put
  | ["br-dictionary"] =>
    if xs.length ≤ Shared.maxPrefix true then some (Shared.File.put {lz := xs}) else none
  | ["br-normalize-dictionary"] => (Shared.File.read true xs).map Shared.File.put
  | ["br-padded", dist, len, byte] =>
    let d ← dist.toNat?
    let r ← len.toNat?
    let b ← byte.toNat?
    if 2 ≤ d ∧ d ≤ xs.length ∧ 0 < r ∧ d+r ≤ 16777216 ∧ b < 256 then
      some (Shared.Padded.emit d r (UInt8.ofNat b))
    else none
  | ["br-repeat", dist, len] =>
    let d ← dist.toNat?
    let n ← len.toNat?
    if 0 < d ∧ d ≤ xs.length ∧ d ≤ 16777200 ∧ 2 ≤ n ∧ n ≤ 16777216 then
      some (Shared.encode xs.toArray d n)
    else none
  | ["br-fused", dist, len] =>
    let d ← dist.toNat?
    let n ← len.toNat?
    if 0 < d ∧ d ≤ xs.length ∧ d ≤ 16777200 ∧ 2 ≤ n ∧ n ≤ 16777216 then
      some (Shared.Fused.portable xs.toArray d n)
    else none
  | ["br-split", dist, len] =>
    let d ← dist.toNat?
    let n ← len.toNat?
    if 0 < d ∧ d ≤ xs.length ∧ d ≤ 16777200 ∧ 2 ≤ n ∧ n ≤ 16777216 then
      some (Shared.Split.encode xs.toArray d n)
    else none
  | ["br-copy", dist, len] =>
    let d ← dist.toNat?
    let n ← len.toNat?
    if 0 < d ∧ d ≤ 67108860 ∧ 2 ≤ n ∧ n ≤ 16777216 then some (Shared.One.emit n d n)
    else none
  | ["br-window", bits] =>
    let n ← bits.toNat?
    if 10 ≤ n ∧ n ≤ 62 then some (Shared.windowStore ⟨n,true⟩ xs) else none
  | ["unbr-chunks", limit, width] =>
    let s ← Brotli.standard
    Brotli.Resume.incremental s.context (Brotli.ordinary s) false (← width.toNat?) (← limit.toNat?) xs
  | ["br-interrupt"] => some Experiments.Interrupt.five
  | ["unbr-resume", limit] =>
    let s ← Brotli.standard
    Brotli.Resume.decode s.context (Brotli.ordinary s) false (← limit.toNat?) xs
  | ["unbr-indexed", limit] =>
    let s ← Brotli.standard
    Shared.Routing.decoder s.context (Brotli.ordinary s) false (← limit.toNat?) xs
  | ["unbr", limit] => Brotli.decompress (← Brotli.standard) (← limit.toNat?) xs
  | ["unbr-narrow", limit] =>
    let s ← Brotli.standard
    Brotli.Narrow.decode s.context (Brotli.ordinary s) true (← limit.toNat?) xs
  | ["unbr-large", limit] =>
    let s ← Brotli.standard
    Brotli.decode s.context (Brotli.ordinary s) true (← limit.toNat?) xs
  | ["gzip"] => some (Gzip.encode xs)
  | ["gzip-fields",flags,size] =>
    if size ∈ ["large","short"] then
      some (Experiments.OptionalHeaders.packet (← flags.toNat?) (size == "large") xs)
    else none
  | ["gzip-skip"] => (Wire.Scanner.finish
      (Gzip.Skip.Compact.feed Gzip.Skip.Compact.start xs)).map Prod.snd
  | ["gzip-extra"] => some (Experiments.Wrappers.extended xs)
  | ["gunzip", limit] => Gzip.decode (← limit.toNat?) xs
  | ["zlib"] => some (Zlib.encode xs)
  | ["unzlib", limit] => Zlib.decode none (← limit.toNat?) xs
  | ["inflate", limit] => Deflate.inflate (← limit.toNat?) xs
  | ["fixed-decode", limit] => Deflate.inflateFixed [] (← limit.toNat?) xs
  | _ => none

def main (args : List String) : IO UInt32 := do
  let xs ← (← IO.getStdin).readBinToEnd
  let result ← match args with
    | ["unbr-indexed-dict",path,limit] => do
      let data := (← IO.FS.readBinFile path).toList
      pure (do Shared.Routing.inflate (← Brotli.standard) (← Shared.File.read true data) (← limit.toNat?) xs.toList)
    | ["unbr-dict",kind,path,limit] => do
      let data := (← IO.FS.readBinFile path).toList
      let provided := match kind with
        | "raw" => if data.length ≤ Shared.maxPrefix true then some (Shared.File.mk data {}) else none
        | "serialized" => Shared.File.read true data
        | _ => none
      pure (do Shared.inflate (← Brotli.standard) (← provided) (← limit.toNat?) xs.toList)
    | ["unzstd-dict",kind,path,limit] | ["unzstd-ring-dict",kind,path,limit] => do
      let data := (← IO.FS.readBinFile path).toList
      let provided := match kind with
        | "raw" => Zstd.rawDictionary data
        | "formatted" => Zstd.readDictionary .rfc data
        | _ => none
      let some d := provided | throw <| IO.userError "Invalid reference dictionary"
      let policy : Zstd.Policy := { Zstd.http with dictionary := fun _ => some d }
      let decoder := if args.head? == some "unzstd-ring-dict" then Zstd.SplitReplay.decode else Zstd.decode
      pure (limit.toNat?.bind fun k => decoder policy k xs.toList)
    | _ => pure (runVector args xs.toList)
  match result with
  | none =>
    IO.eprintln "Invalid command, invalid vector, unsupported scope or resource limit."
    return 1
  | some result =>
    (← IO.getStdout).write ⟨result.toArray⟩
    return 0
