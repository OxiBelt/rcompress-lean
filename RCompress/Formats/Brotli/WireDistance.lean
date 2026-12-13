import RCompress.Formats.Brotli.PacketWire

namespace RCompress.Brotli.Encode
open Wire

variable {p : Distances} {r : Recent} {d n : Nat} {i : Index} {hide : Bool}
  {bs : Books} {ts : Trees} {xs : Bytes}

theorem distance_tree (ts : Trees) (p : Distances) (n : Nat) :
    (ts.coding p).distance 0 n = some ts.distances := by
  have small : min 3 (n-2) < 4 := by omega
  simp [Trees.coding,Write.layout,Coding.distance,small]

theorem read_distance (valid : i.Valid p r d) (reuse : hide = true → i.code = 0)
    (send : Compatible bs ts ⟨xs,n,hide,some i⟩)
    (ctx : ContextTables) (x y : UInt8) (rest : Bits) :
    (Brotli.reference ctx (ts.coding p) {} r ⟨xs.length,n,hide⟩ ⟨{},x,y,xs⟩).run
      (distBits p bs ⟨xs,n,hide,some i⟩ ++ rest) =
    some ((⟨i.code,d,n,contextID ctx 0 x y⟩,{}),rest) := by
  have read := Index.read valid rest
  cases hide with
  | true =>
    have zero := reuse rfl
    have short := (Index.short valid (by omega)).1
    rw [Index.tail,short,show low 0 i.extra = [] by rfl,List.nil_append,zero] at read
    change ((do
      let distance ← p.distance r 0
      return (Reference.mk 0 distance n (contextID ctx 0 x y),({} : Category))) :
      Grammar (Reference × Category)).run rest = _
    rw [Grammar.run_bind,read,Option.bind_some,zero];rfl
  | false =>
    obtain ⟨on,eq⟩ := send.distance i rfl
    have word : distBits p bs ⟨xs,n,false,some i⟩ = bs.distances.word i.code ++ i.tail p := rfl
    rw [word,eq,List.append_assoc]
    change ((do
      let book ← Grammar.requireSome ((ts.coding p).distance 0 n)
      let tag ← book.symbol
      let distance ← p.distance r tag
      return (Reference.mk tag distance n (contextID ctx 0 x y),({} : Category))) :
      Grammar (Reference × Category)).run _ = _
    simp only [distance_tree,Grammar.requireSome,Grammar.run_bind,Grammar.run_pure,Option.bind_some,
      Code.consume on,read]

end RCompress.Brotli.Encode
