import RCompress.Cost.FrozenCost

namespace RCompress.Brotli.Encode.Optimal
open Wire Write.Train

def load (n : Nat) (b : Write.Book) : Option Code := do
  let (code,[]) ← (prefixCode n).run b.bits | none
  return code

def prices (n : Nat) (c : Code) : Array (Option Nat) :=
  Array.ofFn fun i : Fin n =>
    if active c i.val then some (c.word i.val).length else none

def lookup (table : Array (Option Nat)) (i : Nat) := table[i]?.join

def freeze (mode : Config) (ts : Trees) : Rates :=
  let cmd := prices 704 ts.commands
  let dist := prices mode.params.alphabet ts.distances
  ⟨lookup cmd,lookup dist⟩

def parseBooks (mode : Config) (b : Books) : Option Trees := do
  return ⟨← load 256 b.literals,← load 704 b.commands,← load mode.params.alphabet b.distances⟩

def rebuild (b : Write.Book) (c : Code) (f : Nat → Option Nat) (events : List Nat) : Entry :=
  ⟨⟨b.bits,c.word⟩,(events.map (fun i => (f i).getD 0)).sum⟩

def retarget (x : Plan) (ts : Trees) (fees : Rates) (qs : List Packet) : Plan :=
  ⟨x.literals,rebuild x.commands.book ts.commands fees.commands (cmdEvents qs),
    rebuild x.distances.book ts.distances fees.distances (distEvents qs)⟩

variable {n : Nat} {b : Write.Book} {c : Code} {ts : Trees} {mode : Config} {p : Rates}
  {events : List Nat} {x : Plan} {qs : List Packet}

theorem loaded (wire : (prefixCode n).accepts c b.bits) : load n b = some c := by
  have read := (prefixCode n).run_append wire []
  simp only [List.append_nil] at read
  simp [load,read]

theorem rates (wire : (prefixCode n).accepts c b.bits) : Run.Known c (lookup (prices n c)) := by
  have bound := prefix_limited (Grammar.run_append _ wire [])
  intro i k
  by_cases live : c.Active i
  · have inside := bound _ live
    simp [lookup,prices,inside,active_iff,live];exact eq_comm
  · by_cases room : i < n <;> simp [lookup,prices,room,active_iff,live]

theorem recovered (ok : x.Ready mode.params qs) :
    ∃ ts, parseBooks mode x.books = some ts ∧ Describes mode.params x.books ts ∧
      Fixed ts (freeze mode ts) ∧ Supported ts qs ∧
      x.literals.data = words ts.literals (litEvents qs) ∧
      x.commands.data = words ts.commands (cmdEvents qs) ∧
      x.distances.data = words ts.distances (distEvents qs) := by
  obtain ⟨⟨⟨l,lit,ls⟩,paid⟩,⟨⟨a,cmd,used⟩,cost⟩,⟨⟨b,dist,seen⟩,fee⟩⟩ := ok
  refine ⟨⟨l,a,b⟩,?_,⟨lit,cmd,dist⟩,?_,
    ⟨fun i h => (used _ h).1,fun i h => (seen _ h).1⟩,?_,?_,?_⟩
  · simp [parseBooks,Plan.books,loaded lit,loaded cmd,loaded dist]
  · simp only [Fixed,freeze]
    exact ⟨rates cmd,rates dist⟩
  · rw [paid,Write.Train.cost,words]
    exact congrArg List.sum (List.map_congr_left (fun i m => congrArg List.length (ls i m).2))
  · rw [cost,Write.Train.cost,words]
    exact congrArg List.sum (List.map_congr_left (fun i m => congrArg List.length (used i m).2))
  · rw [fee,Write.Train.cost,words]
    exact congrArg List.sum (List.map_congr_left (fun i m => congrArg List.length (seen i m).2))

theorem rebuilt {f : Nat → Option Nat} (wire : (prefixCode n).accepts c b.bits) (fee : Run.Known c f)
    (offered : ∀ i ∈ events, c.Active i) :
    Rated n events (rebuild b c f events) ∧ (rebuild b c f events).data = words c events := by
  have agreement (i : Nat) (hit : i ∈ events) : (f i).getD 0 = (c.word i).length := by
    rw [(fee ..).mpr ⟨offered _ hit,rfl⟩];rfl
  have cost : (rebuild b c f events).data = words c events :=
    congrArg List.sum (List.map_congr_left agreement)
  exact ⟨⟨⟨c,wire,fun i m => ⟨offered i m,rfl⟩⟩,cost⟩,cost⟩

end RCompress.Brotli.Encode.Optimal
