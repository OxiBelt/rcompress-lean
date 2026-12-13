import RCompress.Algorithms.DirectPackets

namespace RCompress.Brotli.Encode
open Wire Write.Train

def extras (p : Distances) (q : Packet) :=
  (tailOf q.command).length +
    match q.distance with
    | none => 0
    | some i => p.bits i.code

def suffix (p : Distances) (qs : List Packet) := (qs.map (extras p)).sum

def sizeBits (w : Nat) (mode : Config) (n : Nat) (x : Plan) (qs : List Packet) :=
  (normal w).wire.length + (Uniform.finalHeader n).length + 13 + x.total + suffix mode.params qs

def sizeBytes (w : Nat) (mode : Config) (n : Nat) (x : Plan) (qs : List Packet) :=
  (sizeBits w mode n x qs+7)/8

variable {p : Distances} {x : Plan} {qs : List Packet}

theorem cost_glue (b : Write.Book) (a z : List Nat) : Write.Train.cost b (a++z) = Write.Train.cost b a + Write.Train.cost b z := by
  simp [Write.Train.cost]

theorem data_cost (p : Distances) (b : Books) (qs : List Packet) :
    (data p b qs).length = Write.Train.cost b.literals (litEvents qs) + Write.Train.cost b.commands (cmdEvents qs) +
      Write.Train.cost b.distances (distEvents qs) + suffix p qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    have words : data p b (q::qs) = wire p b q ++ data p b qs := rfl
    have ls : litEvents (q::qs) = Write.symbols q.literals ++ litEvents qs := rfl
    have cs : Write.Train.cost b.commands (cmdEvents (q::qs)) = (b.commands.word q.tag).length +
        Write.Train.cost b.commands (cmdEvents qs) := rfl
    have tail : suffix p (q::qs) = extras p q + suffix p qs := rfl
    rw [words,List.length_append,wire,List.length_append,List.length_append,tagBits,List.length_append,
      cost_eq,ih,ls,cost_glue,cs,tail,distBits,extras]
    cases eq : q.distance <;>
      simp only [distEvents,List.filterMap_cons,eq,Option.map_none,Option.map_some,List.length_nil,
        List.length_append,Index.tail,low_length,Write.Train.cost,List.map_cons,List.sum_cons] <;> omega

theorem exact_bits {mode : Config} (w n : Nat) (ready : x.Ready mode.params qs) :
    ((normal w).wire ++ block mode n x.books qs).length = sizeBits w mode n x qs := by
  obtain ⟨⟨_,lit⟩,⟨_,cmd⟩,_,dist⟩ := ready
  simp only [block,preludeBits,List.length_append,controls_size,data_cost,sizeBits,Plan.total,
    Entry.total,Plan.books,lit,cmd,dist]
  omega

theorem exact_bytes {mode : Config} (w n : Nat) (ready : x.Ready mode.params qs) :
    (emit w mode n x.books qs).length = sizeBytes w mode n x qs := by
  rw [emit,pack_length,exact_bits w n ready];rfl

end RCompress.Brotli.Encode
