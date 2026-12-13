import RCompress.Algorithms.Freeze

namespace RCompress.Brotli.Encode.Optimal
open Wire Write.Train

def overhead (x : Plan) :=
  x.literals.total + x.commands.book.bits.length + x.distances.book.bits.length

def key (x : Plan) := (x.literals.book.bits,x.commands.book.bits,x.distances.book.bits)

def charge (mode : Config) (x : Plan) (qs : List Packet) := x.total + suffix mode.params qs

structure Engine where
  eval : Config → Rates → Recent → List Phrase → Option Answer
  optimal : ∀ {w : Nat} {ps : List Phrase}, legal w → (∀ q ∈ ps, Feasible w q) →
    ∀ mode p r, Best mode p r ps (eval mode p r ps)

def backward : Engine := ⟨run,fun width valid => Optimal.optimal width valid⟩

def usingEngine (solver : Engine) (mode : Config) (x : Plan) (ps : List Phrase) : Option Candidate := do
  let trees ← parseBooks mode x.books
  let p := freeze mode trees
  let best ← solver.eval mode p {} ps
  return ⟨mode,best.packets,retarget x trees p best.packets⟩

def refinePlan := usingEngine backward

variable {mode : Config} {x y : Plan} {ps : List Phrase} {qs xs : List Packet}
  {ts : Trees} {p : Rates} {a : Answer} {r : Recent}

theorem same_books (mode : Config) (eq : key x = key y) :
    parseBooks mode x.books = parseBooks mode y.books := by
  simp only [key,Prod.mk.injEq] at eq
  simp only [parseBooks,Plan.books,load,eq.1,eq.2.1,eq.2.2]

theorem amount_eq (cmd : x.commands.data = words ts.commands (cmdEvents qs))
    (dist : x.distances.data = words ts.distances (distEvents qs)) :
    charge mode x qs = overhead x + amount mode ts qs := by
  simp only [charge,overhead,amount,Plan.total,Entry.total,cmd,dist];omega

theorem recognized (valid : x.Ready mode.params qs) (route : Schedule mode.params {} ps qs r)
    (loaded : parseBooks mode x.books = some ts) :
    (Answer.mk (amount mode ts qs) qs).sound mode (freeze mode ts) {} ps ∧
    charge mode x qs = overhead x + amount mode ts qs ∧
    x.literals.data = words ts.literals (ps.flatMap (fun q => Write.symbols q.literals)) := by
  obtain ⟨trees,got,_,known,active,letters,cmd,dist⟩ := recovered valid
  rw [loaded] at got;cases got
  exact ⟨⟨⟨_,route⟩,(valued known).mpr ⟨active,rfl⟩⟩,amount_eq cmd dist,
    by rwa [← route.events.1]⟩

theorem retargeted (ready : x.Ready mode.params xs) (before : Schedule mode.params {} ps xs r)
    (desc : Describes mode.params x.books ts) (known : Fixed ts p)
    (solution : a.sound mode p {} ps) :
    let y := retarget x ts p a.packets
    y.Ready mode.params a.packets ∧ key y = key x ∧
      charge mode y a.packets = overhead x + a.amount := by
  obtain ⟨⟨final,made⟩,paid⟩ := solution
  obtain ⟨⟨commands,distances⟩,exact⟩ := (valued known).mp paid
  obtain ⟨one,tags⟩ := rebuilt desc.2.1 known.1 commands
  obtain ⟨two,codes⟩ := rebuilt desc.2.2 known.2 distances
  have same : litEvents a.packets = litEvents xs :=
    made.events.1.trans before.events.1.symm
  have literals : Rated 256 (litEvents a.packets) x.literals := by rw [same];exact ready.1
  refine ⟨⟨literals,one,two⟩,rfl,?_⟩
  rw [amount_eq (ts := ts) (x := retarget x ts p a.packets) tags codes,exact]
  rfl

end RCompress.Brotli.Encode.Optimal
