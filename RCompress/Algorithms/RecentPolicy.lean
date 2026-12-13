import RCompress.Algorithms.TailMenu
import RCompress.Formats.Brotli.PhraseEncode

namespace RCompress.Brotli.Encode

/-- Try the hidden last distance, then the first matching basis,
    then the explicit number. Keep terminal copy length two. -/
def immediate (mode : Config) (r : Recent) : Phrase → Packet
  | .tail xs => tailPacket xs false 2
  | .back xs d n =>
    if d == r.last && canSkip xs n then repeatPacket xs n
    else
      let index := match (aliasCodes r d).head? with
        | none => numeric mode.params d
        | some i => Index.mk i 0
      ordinaryPacket xs n index

theorem immediate_first (mode : Config) (r : Recent) (q : Phrase) :
    (options mode r q).head? = some (immediate mode r q) := by
  cases q with
  | tail xs => rfl
  | back xs d n =>
    rw [immediate,options,copyMenu]
    split
    · rfl
    · rw [List.nil_append,aliases]
      cases aliasCodes r d <;> rfl

def roll (choose : Recent → Phrase → Packet) (r : Recent) (prior : List Packet) :
    List Phrase → List Packet
  | [] => prior.reverse
  | q::ps =>
    let packet := choose r q
    roll choose (following r q packet) (packet::prior) ps

def nearest (mode : Config) (r : Recent) (ps : List Phrase) :=
  roll (immediate mode) r [] ps

structure Scheduler (w : Nat) (mode : Config) where
  packets : Recent → List Phrase → List Packet
  sound : legal w → ∀ r ps, (∀ q ∈ ps, Feasible w q) →
    ∃ t, Schedule mode.params r ps (packets r ps) t

def directPolicy (w : Nat) (mode : Config) : Scheduler w mode :=
  ⟨fun _ ps => direct mode ps,fun width r _ live => direct_ok width live mode r⟩

theorem nearest_ok {w : Nat} (width : legal w) (mode : Config) (r : Recent)
    (prior : List Packet) (ps : List Phrase) (valid : ∀ q ∈ ps, Feasible w q) :
    ∃ qs t, roll (immediate mode) r prior ps = prior.reverse ++ qs ∧
      Schedule mode.params r ps qs t := by
  induction ps generalizing r prior with
  | nil => exact ⟨[],_,(List.append_nil _).symm,.nil r⟩
  | cons q ps ih =>
    obtain ⟨fit,ok⟩ := List.forall_mem_cons.mp valid
    have head := option_sound width fit (List.mem_of_mem_head? (immediate_first mode r q))
    obtain ⟨qs,t,eq,tail⟩ := ih (following r q (immediate mode r q)) (immediate mode r q::prior) ok
    refine ⟨_,_,?_,.cons head tail⟩
    rw [roll,eq,List.reverse_cons,List.append_assoc,List.singleton_append]

def recentPolicy (w : Nat) (mode : Config) : Scheduler w mode where
  packets := nearest mode
  sound width r ps fit := by
    obtain ⟨qs,t,eq,steps⟩ := nearest_ok width mode r [] ps fit
    exact ⟨t,by rw [nearest,eq];exact steps⟩

def trainedWith {w : Nat} {mode : Config} (method : Method) (f : Scheduler w mode) :
    Pipeline w where
  solve ps := do
    let qs := f.packets {} ps
    return ⟨mode,qs,← train method mode qs⟩
  valid width ps fit := by
    obtain ⟨t,sched⟩ := f.sound width {} ps fit
    obtain ⟨x,hit,books⟩ := trained method sched
    exact ⟨⟨mode,f.packets {} ps,x⟩,by simp [hit],⟨t,sched⟩,books⟩

end RCompress.Brotli.Encode
