import RCompress.Formats.Brotli.PhraseStream
import RCompress.Formats.Brotli.LiteralTrain

namespace RCompress.Brotli.Encode
open Wire Write.Train

def explicitPacket (mode : Config) : Phrase → Packet
  | .tail xs => ⟨xs,2,false,none⟩
  | .back xs d n => ⟨xs,n,false,some (numeric mode.params d)⟩

def direct (mode : Config) (ps : List Phrase) := ps.map (explicitPacket mode)

variable {w : Nat} {q : Phrase} {ps : List Phrase} {packets : List Packet}
  {r t : Recent} {mode : Config}

theorem explicit_ok (width : legal w) (valid : Feasible w q) (mode : Config) (r : Recent) :
    ∃ t, Spells mode.params r q (explicitPacket mode q) t := by
  cases q with
  | tail xs =>
    exact ⟨r,.tail (Write.fill_valid valid.2)⟩
  | back xs d n =>
    obtain ⟨positive,bound,low,total⟩ := valid
    have enough := Nat.le_trans (Nat.le_trans bound (size_bound width)) (room mode)
    have inside := (numeric_ok (p := mode.params) rfl positive enough r).1
    have command : Command.Valid ⟨xs.length,n,false⟩ := by
      simp [Command.Valid]
      omega
    exact ⟨_,.back command inside (by simp)⟩

theorem direct_ok (width : legal w) (valid : ∀ q ∈ ps, Feasible w q) (mode : Config) (r : Recent) :
    ∃ t, Schedule mode.params r ps (direct mode ps) t := by
  induction ps generalizing r with
  | nil => exact ⟨r,.nil r⟩
  | cons q ps ih =>
    obtain ⟨first,tail⟩ := List.forall_mem_cons.mp valid
    obtain ⟨s,head⟩ := explicit_ok width first mode r
    obtain ⟨t,later⟩ := ih tail s
    exact ⟨t,.cons head later⟩

structure Plan where
  literals : Entry
  commands : Entry
  distances : Entry

def Plan.books (q : Plan) : Books := ⟨q.literals.book,q.commands.book,q.distances.book⟩

def Plan.total (q : Plan) := q.literals.total + q.commands.total + q.distances.total

def Plan.Ready (p : Distances) (packets : List Packet) (x : Plan) :=
  Rated 256 (litEvents packets) x.literals ∧
  Rated 704 (cmdEvents packets) x.commands ∧
  Rated p.alphabet (distEvents packets) x.distances

theorem Plan.Ready.sends {p : Distances} {x : Plan} (ready : x.Ready p packets) :
    Sends p x.books packets := ⟨ready.1.1,ready.2.1.1,ready.2.2.1⟩

inductive Method where
  | payload
  | sweep
  deriving BEq, DecidableEq, Repr, Inhabited

def learn (method : Method) (n : Nat) (events : List Nat) :=
  match method with
  | .payload => quick n events
  | .sweep => fitBooks n events

def train (method : Method) (mode : Config) (packets : List Packet) : Option Plan := do
  let lit ← learn method 256 (litEvents packets)
  let cmd ← learn method 704 (cmdEvents packets)
  let dist ← learn method mode.params.alphabet (distEvents packets)
  return ⟨lit,cmd,dist⟩

theorem learned (method : Method) {n : Nat} {events : List Nat} (cap : n ≤ 32768)
    (src : Write.Train.Source n events) : ∃ x, learn method n events = some x ∧ Rated n events x := by
  cases method with
  | payload =>
    obtain ⟨x,hit,ok,_⟩ := pure_ok cap src
    exact ⟨x,hit,ok⟩
  | sweep =>
    obtain ⟨x,hit,ok,_⟩ := found cap src
    exact ⟨x,hit,ok⟩

theorem trained (method : Method) (sched : Schedule mode.params r ps packets t) :
    ∃ x, train method mode packets = some x ∧ x.Ready mode.params packets := by
  obtain ⟨_,a,b,c⟩ := sched.events
  obtain ⟨lit,l,lc⟩ := learned method (by decide : 256 ≤ 32768) ⟨by decide,a⟩
  obtain ⟨cmd,j,jc⟩ := learned method (by decide : 704 ≤ 32768) ⟨by decide,b⟩
  obtain ⟨low,high⟩ := extent mode
  obtain ⟨dist,i,ic⟩ := learned method (by omega : mode.params.alphabet ≤ 32768)
    (events := distEvents packets) ⟨by omega,fun _ h => (c _ h).1⟩
  exact ⟨⟨lit,cmd,dist⟩,by simp [train,l,j,i],lc,jc,ic⟩

end RCompress.Brotli.Encode
