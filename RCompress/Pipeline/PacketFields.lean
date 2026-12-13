import RCompress.Cost.PhrasePrice

namespace RCompress.Brotli.Encode.Packed
open Wire

def table (n : Nat) (b : Write.Book) :=
  Array.ofFn (fun i : Fin n => Reservoir.ofBits ((b.word i.val).take 15))

def get (t : Array Reservoir) (i : Nat) := t[i]?.getD ⟨0,0⟩

structure Cache where
  literals : Array Reservoir
  commands : Array Reservoir
  distances : Array Reservoir

def cache (p : Distances) (bs : Books) : Cache :=
  ⟨Write.cells bs.literals,table 704 bs.commands,table p.alphabet bs.distances⟩

def extra (ranges : List Band) (n : Nat) : Reservoir :=
  let b := Band.selected ranges n
  ⟨n-b.base,b.width⟩

def lengths (q : Packet) :=
  (extra inserts q.literals.length).join (extra copies q.copyLength)

def ref (p : Distances) (tabs : Cache) (i : Index) :=
  (get tabs.distances i.code).join ⟨i.extra,p.bits i.code⟩

variable {w n lo hi : Nat} {b : Write.Book} {c : Code} {bands : List Band}
  {p : Distances} {ts : Trees} {bs : Books} {q : Packet}

theorem total (mode : Config) (bs : Books) :
    let t := cache mode.params bs
    t.literals.size+t.commands.size+t.distances.size ≤ 1480 := by
  have := extent mode
  simp only [cache,Write.cells,table,Array.size_ofFn]
  omega

theorem lookup (n : Nat) (b : Write.Book) (w : Nat) : (get (table n b) w).size ≤ 15 := by
  by_cases small : w < n
  · simp [get,table,small,Reservoir.ofBits];omega
  · simp [get,table,small]

theorem word_ok (book : (prefixCode n).accepts c b.bits) (valid : b.Agrees c w) :
    get (table n b) w = Reservoir.ofBits (b.word w) := by
  have small := prefix_limited (Grammar.run_append _ book []) w valid.1
  have len : (b.word w).length ≤ 15 := by rw [valid.2];exact Write.max_width book w
  simp [get,table,small,List.take_of_length_le len]

theorem extra_ok (fit : Band.check lo hi bands) (cap : bands.all (·.width ≤ 24))
    (lower : lo ≤ n) (upper : n < hi) :
    (extra bands n).size ≤ 24 ∧ extra bands n = Reservoir.ofBits (Band.tailBits bands n) := by
  obtain ⟨b,here,_,_,cost⟩ := Band.locate fit lower upper
  have len := of_decide_eq_true (List.all_eq_true.mp cap _ (List.mem_of_getElem? here))
  simp only [extra,Band.tailBits,Band.selected_at here]
  exact ⟨len,(Reservoir.Valid.repr (r := ⟨n-b.base,b.width⟩) cost).symm⟩

theorem length_safe (cmd : q.command.Valid) :
    (lengths q).size ≤ 48 ∧ lengths q = Reservoir.ofBits (tailOf q.command) := by
  obtain ⟨left,right,last,_⟩ := cmd
  obtain ⟨a,aa⟩ := extra_ok inserts_ok (by decide +kernel) (Nat.zero_le _) left
  obtain ⟨b,bb⟩ := extra_ok copies_ok (by decide +kernel) right last
  refine ⟨Nat.add_le_add a b,?_⟩
  rw [tailOf,Reservoir.ofBits_append,← aa,← bb]
  rfl

theorem ref_safe {i : Index} (ordinary : p.large = false)
    (h : Describes p bs ts) (send : Compatible bs ts q) (present : q.distance = some i)
    (allowed : p.allowed i.code) (small : i.extra < 2^p.bits i.code) :
    (ref p (cache p bs) i).size ≤ 39 ∧
    ref p (cache p bs) i = Reservoir.ofBits (distBits p bs q) := by
  have size : p.bits i.code ≤ 24 := by simpa [Distances.cap,ordinary] using p.bit_limit allowed
  have hit := word_ok h.2.2 (send.distance i present)
  refine ⟨Nat.add_le_add (lookup _ _ _) size,?_⟩
  rw [distBits,present]
  simp only [ref,cache,hit,Index.tail,Reservoir.ofBits_append]
  exact congrArg ((Reservoir.ofBits (bs.distances.word i.code)).join ·) (Reservoir.Valid.repr (r := ⟨i.extra,p.bits i.code⟩) small).symm

end RCompress.Brotli.Encode.Packed
