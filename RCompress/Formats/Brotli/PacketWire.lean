import RCompress.Formats.Brotli.PhraseBooks

namespace RCompress.Brotli.Encode
open Wire

def tagBits (bs : Books) (q : Packet) := bs.commands.word q.tag ++ tailOf q.command

def distBits (p : Distances) (bs : Books) (q : Packet) :=
  match q.distance with
  | none => []
  | some i => bs.distances.word i.code ++ i.tail p

def wire (p : Distances) (bs : Books) (q : Packet) :=
  tagBits bs q ++ (Write.emit bs.literals q.literals ++ distBits p bs q)

def data (p : Distances) (bs : Books) (qs : List Packet) := qs.flatMap (wire p bs)

variable {p : Distances} {bs : Books} {ts : Trees} {q : Packet} {b : Write.Book} {xs : Bytes}

theorem read_command (valid : q.command.Valid) (on : Compatible bs ts q) (p : Distances) (r : Bits) :
    (command (ts.coding p) {}).run (tagBits bs q ++ r) = some ((q.command,{}),r) := by
  obtain ⟨fit,read⟩ := command_roundtrip valid r
  obtain ⟨live,equal⟩ := on.command
  unfold Packet.tag at live
  rw [tagBits,equal,List.append_assoc]
  change ((do
    let tag ← ts.commands.symbol
    if tag < 704 then
      let v ← commandLengths tag
      pure (v,({} : Category))
    else Grammar.reject) : Grammar (Command × Category)).run _ = _
  simp only [Grammar.run_bind,Code.consume live,Option.bind_some,Packet.tag,fit,↓reduceIte,read,
    Grammar.run_pure]

theorem read_bytes (valid : ∀ i ∈ Write.symbols xs, b.Agrees ts.literals i) (p : Distances)
    (t : ContextTables) (x y : UInt8) (rev : Bytes) (rest : Bits) :
    ∃ a z, (literals t (ts.coding p) {} x y rev xs.length).run (Write.emit b xs ++ rest) =
      some (⟨{},a,z,rev.reverse ++ xs⟩,rest) :=
  Write.read_as p valid ts.commands ts.distances t x y rev rest

end RCompress.Brotli.Encode
