import RCompress.Formats.Zstd.Catalogue.RegistryReport

import RCompress.Formats.Zstd.Dict.DictRequest

namespace RCompress.Zstd.Catalogue

open Dict

def namedFile (id distance : Nat) (data : Bytes) : Entry :=
  ⟨id,.formatted ((Echo.context id distance data).emit compact)⟩

variable {c : Contract} {es : List Entry} {s : Store c} {id distance n k : Nat}
  {data wire : Bytes} {parts : List Bytes}

theorem chosen (hit : provision c es = .ok s) (member : namedFile id distance data ∈ es)
    (ok : Echo.Ready id distance n data) :
    chooseDictionary s.settings id =
      some ((Echo.context id distance data).value standard.tables) := by
  have h := provisionIff.mp hit
  obtain ⟨d,valid⟩ := (complete h).1.2 _ member
  have desc : Describes c.rule (namedFile id distance data).src
      ((Echo.context id distance data).value standard.tables) :=
    Dict.pack compact_ok (Echo.legal ok c.rule _)
  have eq := valid.1.unique desc
  exact (selectIff h).mpr (.inl ⟨_,member,rfl,eq ▸ valid⟩)

theorem oneFrame {cfg : Policy} {d : Dictionary} {bs x : Bytes} {last : Tracks}
    (small : bs.length ≤ 131072) (bound : d.id < 2^32) (wide : 131072 ≤ cfg.maxWindow)
    (supply : chooseDictionary cfg d.id = some d)
    (valid : Part ⟨131072,d.content,cfg.rule⟩ d.tracks [] (lastBlock bs) x last) :
    Stream cfg (frame d.id [lastBlock bs] false x) x := by
  have fits : (lastBlock bs).Valid 131072 := ⟨by exact (by decide : 2 < 3),small,rfl,small⟩
  have framedBlocks : BlockStream 131072 [lastBlock bs] (body [lastBlock bs]) := by
    rw [body,List.flatMap_singleton]
    exact .last (Block.shape_iff.mpr ⟨fits,rfl⟩) rfl
  apply framed (last := last) bound supply wide framedBlocks _ false
  simpa only [List.append_nil] using Decoded.cons valid (Decoded.nil ..)

theorem echoStream (hit : provision c es = .ok s) (member : namedFile id distance data ∈ es)
    (wide : 131072 ≤ c.window) (ok : Echo.Ready id distance n data)
    (got : Echo.command id n = some wire) :
    Stream s.settings wire (Echo.target data distance n) := by
  obtain ⟨bs,pay,_⟩ := Echo.ready ok.least ok.maximum
  have emitted := (Echo.same id n (Echo.target data distance n)).trans got
  rw [transmit,pay,Option.map_some,Option.some.injEq] at emitted
  obtain ⟨small,last,valid⟩ := coded (t := standard.tables) compact_ok.sized
    (Echo.echo ok.position ok.inside ok.least ok.maximum id c.rule) pay
  rw [← emitted]
  exact oneFrame (cfg := s.settings) (d := (Echo.context id distance data).value standard.tables)
    (last := last) small ok.high wide (chosen hit member ok) valid

theorem deliverEcho (hit : provision c es = .ok s) (member : namedFile id distance data ∈ es)
    (wide : 131072 ≤ c.window) (ok : Echo.Ready id distance n data)
    (got : Echo.command id n = some wire) (same : parts.flatten = wire) :
    s.file k parts = .ok (Echo.target data distance n) ↔ n ≤ k := by
  rw [Store.fileEq,Report.success,same,and_iff_right (echoStream hit member wide ok got)]
  simp [Echo.target,LZ.periodic]

end RCompress.Zstd.Catalogue
