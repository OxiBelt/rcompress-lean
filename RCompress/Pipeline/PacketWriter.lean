import RCompress.Pipeline.PacketFields
import RCompress.Pipeline.JoinedPush

namespace RCompress.Brotli.Encode.Packed
open Wire

def append (p : Distances) (tabs : Cache) (s : Writer) (q : Packet) : Writer :=
  let start := Writer.joined 64 s (get tabs.commands q.tag) (lengths q)
  let mid := Writer.feed 64 (Write.field tabs.literals) start q.literals
  match q.distance with
  | none => mid
  | some i => Writer.push 64 mid (ref p tabs i)

def send (p : Distances) (bs : Books) (s : Writer) (qs : List Packet) :=
  qs.foldl (append p (cache p bs)) s

def prefixBits (w : Nat) (mode : Config) (n : Nat) (bs : Books) :=
  (normal w).wire ++ (Uniform.finalHeader n ++ preludeBits mode bs)

def state (w : Nat) (mode : Config) (n : Nat) (bs : Books) (qs : List Packet) :=
  send mode.params bs (Writer.feed 64 Write.flag {} (prefixBits w mode n bs)) qs

def write (w : Nat) (mode : Config) (n : Nat) (bs : Books) (qs : List Packet) :=
  (state w mode n bs qs).finish

variable {r t : Recent} {p : Distances} {bs : Books} {trees : Trees} {q : Packet}
  {part : Phrase} {s : Writer} {mode : Config} {ps : List Phrase} {qs : List Packet}

theorem usable (spell : Spells p r part q t) {i : Index} (chosen : q.distance = some i) :
    i.extra < 2^p.bits i.code := by
  cases spell with
  | tail => simp [Packet.distance] at chosen
  | @back xs d n hide k _ ok =>
    cases hide with
    | true => contradiction
    | false => cases chosen;exact ok.2.1

set_option maxRecDepth 4096 in
theorem scalar (width : p.large = false) (headers : Describes p bs trees)
    (spell : Spells p r part q t) (on : Compatible bs trees q) (ready : s.Valid) :
    let next := append p (cache p bs) s q
    Writer.Limited 64 next ∧ next.bits = s.bits ++ wire p bs q := by
  let tabs := cache p bs
  let code := get tabs.commands q.tag
  let start := Writer.joined 64 s code (lengths q)
  let mid := Writer.feed 64 (Write.field tabs.literals) start q.literals
  have same := word_ok headers.2.1 on.command
  change code = Reservoir.ofBits (bs.commands.word q.tag) at same
  obtain ⟨le,equal⟩ := length_safe spell.valid
  have valid : code.Valid := by rw [same];exact Reservoir.ofBits_valid _
  have ok : (lengths q).Valid := by rw [equal];exact Reservoir.ofBits_valid _
  obtain ⟨after,head⟩ := Writer.fits_pair (w := 64) ready valid ok (by omega)
  have front : start.bits = s.bits ++ tagBits bs q := by
    rw [same,equal,Reservoir.bits_ofBits,Reservoir.bits_ofBits] at head
    change _ = s.bits ++ (bs.commands.word q.tag ++ tailOf q.command)
    unfold start;rw [same,equal];exact head
  have bounds : Writer.Limited 64 mid := by
    apply Writer.fit_all after
    intro b _
    obtain ⟨active,small⟩ := Write.capped bs.literals b
    exact ⟨active,by change (Write.field (Write.cells bs.literals) b).size+7 ≤ 64;omega⟩
  have emitted : mid.bits = start.bits ++ Write.emit bs.literals q.literals := by
    have output := (Writer.feed_ok (limit := 64) (xs := q.literals)
      (encode := Write.field tabs.literals) after.1 (fun _ _ => (Write.capped _ _).1)).2
    refine output.trans (congrArg (start.bits ++ ·) ?_)
    rw [Write.emit,List.flatMap_def,List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro b mem
    obtain ⟨_,eq⟩ := Write.agreement on.literals b mem
    change (Write.field (Write.cells bs.literals) b).bits = _
    rw [Write.cell,eq,List.take_of_length_le (Write.max_width headers.1 _),Reservoir.bits_ofBits]
  simp only [append]
  cases hit : q.distance with
  | none =>
    refine ⟨bounds,?_⟩
    change mid.bits = _
    rw [emitted,front,wire,distBits,hit];simp [List.append_assoc]
  | some i =>
    obtain ⟨cap,dist⟩ := ref_safe width headers on hit (spell.allowed _ hit) (usable spell hit)
    have fit : (ref p tabs i).Valid := by rw [show tabs = cache p bs by rfl,dist];exact Reservoir.ofBits_valid _
    obtain ⟨endOK,finish⟩ := Writer.push_ok (w := 64) bounds.1 fit
    refine ⟨⟨endOK,Writer.push_size (r := ref p tabs i) bounds.1 (by unfold tabs;omega)⟩,?_⟩
    change (Writer.push 64 mid (ref p tabs i)).bits = _
    have out : (ref p tabs i).bits = distBits p bs q := by
      unfold tabs;rw [dist,Reservoir.bits_ofBits]
    rw [finish,emitted,front,out,wire,List.append_assoc,List.append_assoc]

end RCompress.Brotli.Encode.Packed
