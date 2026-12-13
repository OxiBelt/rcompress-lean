import RCompress.Spec.Spelling
import RCompress.Pipeline.InsertPack

namespace RCompress.Brotli.Encode
open Wire

structure Books where
  literals : Write.Book
  commands : Write.Book
  distances : Write.Book

structure Trees where
  literals : Code
  commands : Code
  distances : Code

def Trees.coding (ts : Trees) (p : Distances) : Coding :=
  Write.layout p ts.literals ts.commands ts.distances

def controls (mode : Config) :=
  false :: false :: false :: (low 2 mode.post.val ++ low 4 mode.direct.val ++ List.replicate 4 false)

def preludeBits (mode : Config) (bs : Books) :=
  controls mode ++ (bs.literals.bits ++ (bs.commands.bits ++ bs.distances.bits))

def Describes (p : Distances) (bs : Books) (ts : Trees) :=
  (prefixCode 256).accepts ts.literals bs.literals.bits ∧
  (prefixCode 704).accepts ts.commands bs.commands.bits ∧
  (prefixCode p.alphabet).accepts ts.distances bs.distances.bits

def Sends (p : Distances) (bs : Books) (qs : List Packet) :=
  bs.literals.Sends 256 (litEvents qs) ∧
  bs.commands.Sends 704 (cmdEvents qs) ∧
  bs.distances.Sends p.alphabet (distEvents qs)

structure Compatible (bs : Books) (ts : Trees) (q : Packet) : Prop where
  literals : ∀ i ∈ Write.symbols q.literals, bs.literals.Agrees ts.literals i
  command : bs.commands.Agrees ts.commands q.tag
  distance : ∀ i, q.distance = some i → bs.distances.Agrees ts.distances i.code

variable {p : Distances} {bs : Books} {ts : Trees} {qs : List Packet} {mode : Config}

theorem Sends.wire (cover : Sends p bs qs) :
    ∃ ts, Describes p bs ts ∧ ∀ q ∈ qs, Compatible bs ts q := by
  obtain ⟨⟨l,lit,first⟩,⟨c,cmd,second⟩,⟨d,dist,third⟩⟩ := cover
  refine ⟨⟨l,c,d⟩,⟨lit,cmd,dist⟩,?_⟩
  intro q m
  exact ⟨fun _ h => first _ (List.mem_flatMap.mpr ⟨q,m,h⟩),second _ (List.mem_map_of_mem m),
    fun i found => third _ (List.mem_filterMap.mpr ⟨q,m,by simp [found]⟩)⟩

theorem controls_size (mode : Config) : (controls mode).length = 13 := by simp [controls]

theorem start (mode : Config) (xs : Bits) :
    (coding false).run (controls mode ++ xs) = (do
      let (lit,a) ← (prefixCode 256).run xs
      let (cmd,r) ← (prefixCode 704).run a
      let (dist,z) ← (prefixCode mode.params.alphabet).run r
      return (({},Trees.coding ⟨lit,cmd,dist⟩ mode.params),z)) := by
  have first (r : Bits) : category.run (false::r) = some ({},r) := rfl
  let finish : Grammar (Categories × Coding) := do
    let lit ← Grammar.many (prefixCode 256) 1
    let cmd ← Grammar.many (prefixCode 704) 1
    let dist ← Grammar.many (prefixCode mode.params.alphabet) 1
    if dist.all (distanceBookOK mode.params) then
      return ({},⟨mode.params,#[0],Array.replicate 64 0,Array.replicate 4 0,
        lit.toArray,cmd.toArray,dist.toArray⟩)
    else Grammar.reject
  have e : (coding false).run (controls mode ++ xs) = finish.run xs := by
    simp only [controls,List.cons_append,List.append_assoc,coding,Grammar.run_bind,
      first,Option.bind_some,Grammar.run_field,readLow_emit (show mode.post.val < 2^2 from mode.post.isLt),
      readLow_emit (show mode.direct.val < 2^4 from mode.direct.isLt)]
    rfl
  rw [e]
  simp only [finish,Grammar.many,Grammar.run_bind,Grammar.run_pure,Option.bind_eq_bind,
    Option.bind_some]
  cases (prefixCode 256).run xs with
  | none => rfl
  | some pair =>
    obtain ⟨a,r⟩ := pair
    simp only [Option.bind_some]
    cases (prefixCode 704).run r with
    | none => rfl
    | some pair =>
      obtain ⟨b,s⟩ := pair
      simp only [Option.bind_some]
      cases (prefixCode mode.params.alphabet).run s <;> rfl

theorem preamble (h : Describes mode.params bs ts) :
    (coding false).accepts ({},ts.coding mode.params) (preludeBits mode bs) := by
  obtain ⟨lit,cmd,dist⟩ := h
  have last := Grammar.run_append _ dist []
  rw [List.append_nil] at last
  apply accept_of_run
  rw [preludeBits,start,Grammar.run_append _ lit]
  simp only [Option.bind_eq_bind,Option.bind_some,Grammar.run_append _ cmd,last]
  rfl

end RCompress.Brotli.Encode
