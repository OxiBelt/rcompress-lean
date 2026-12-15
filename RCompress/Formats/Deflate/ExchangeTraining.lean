import RCompress.Formats.Deflate.ExchangeWindow

namespace RCompress.Deflate.Describe.Transpose.Iterate
open RCompress.Deflate.Dynamic LZ

structure Data where
  literal : Array Nat
  distance : Array Nat

def counts (b : Books) (ts : List Token) : Data :=
  ⟨(weights .literal b ts).toArray,(weights .distance b ts).toArray⟩

def prepare (p : Prices) (b : Books) (d : Data) : Board :=
  let index := Pulse.Flank.table (Joint.input b)
  ⟨⟨p,index,0,d.literal⟩,⟨p,index,b.literals.length,d.distance⟩⟩

theorem prepared (p : Prices) (b : Books) (ts : List Token) :
    prepare p b (counts b ts) = board p b ts := rfl

theorem invariant {x : Ticket} {b : Books} (ok : x.Valid b) (ts : List Token) :
    counts (revise b x ok) ts = counts b ts := by
  rcases x with ⟨(_|_),m⟩
  · change m.Legal b.literals at ok
    simp only [counts,weights,revise,Side.widths,ok.perm.length_eq]
  · change m.Legal b.distances at ok
    simp only [counts,weights,revise,Side.widths,ok.perm.length_eq]

def retain (q : Board) (b : Books) :=
  (Sweep.scan q.l .literal b.literals.toArray b.literals.length).result ++
  (Sweep.scan q.d .distance b.distances.toArray b.distances.length).result

theorem offered (p : Prices) (b : Books) (ts : List Token) :
    retain (board p b ts) b = Sweep.candidates p b ts := rfl

end RCompress.Deflate.Describe.Transpose.Iterate

namespace RCompress.Deflate.Describe.Transpose.Iterate
open RCompress.Deflate.Dynamic LZ

inductive Decision where
  | stop
  | change (b : Books) (saving : Nat)

def update (q : Board) (b : Books) : Option Ticket → Decision
  | none => .stop
  | some x =>
    if ok : x.Valid b then
      let delta := q.price x
      if delta < 0 then .change (revise b x ok) (-delta).toNat else .stop
    else .stop

def step (p : Prices) (b : Books) (d : Data) :=
  let q := prepare p b d
  let tests := retain q b
  (update q b (q.pick tests),tests.length)

def Stationary (p : Prices) (b : Books) (ts : List Token) :=
  ∀ x : Ticket, ∀ ok : x.Valid b,
    objective p b ts ≤ objective p (revise b x ok) ts

def Correct (p : Prices) (b : Books) (ts : List Token) : Decision → Prop
  | .stop => Stationary p b ts
  | .change c gain =>
    Improves p ts b c ∧ counts c ts = counts b ts ∧ 0 < gain ∧
    objective p b ts = objective p c ts + gain ∧
    ∀ x : Ticket, ∀ ok : x.Valid b,
      objective p c ts ≤ objective p (revise b x ok) ts

end RCompress.Deflate.Describe.Transpose.Iterate

namespace RCompress.Deflate.Describe.Transpose.Iterate
open RCompress.Deflate.Dynamic LZ

variable {p : Prices} {ts : List Token} {b : Books} {h out : Bytes} {offer : Option Ticket}

theorem change (path : Expands limits h ts out) (send : Sendable b ts)
    (win : Optimal p b ts offer) :
    Correct p b ts (update (board p b ts) b offer) := by
  cases offer with
  | none => exact win.2
  | some x =>
    have valid := win.1 _ rfl
    have cost : (board p b ts).price x = estimate p b ts x :=
      congrFun (quote_eq p b ts) x
    have improve := committed path send p (some x)
    have best := win.2
    rw [commit,decideMove,dite_eq_left valid] at improve best
    rw [update,dite_eq_left valid]
    dsimp only
    rw [cost]
    split
    next neg =>
      rw [ite_eq_left neg] at improve best
      rw [Correct]
      refine ⟨improve,invariant valid ts,?_,?_,best⟩ <;>
        rw [forecast valid] at neg ⊢ <;> omega
    next no =>
      rw [ite_eq_right no] at best
      exact best

theorem progress (p : Prices) (path : Expands limits h ts out) (send : Sendable b ts) :
    Correct p b ts (step p b (counts b ts)).1 ∧
    (step p b (counts b ts)).2 ≤ 5406 := by
  simp only [step,prepared,offered]
  exact ⟨change path send (Sweep.minimum ..),Sweep.maximum p b ts send.size⟩

end RCompress.Deflate.Describe.Transpose.Iterate

namespace RCompress.Deflate.Describe.Transpose.Iterate
open RCompress.Deflate.Dynamic LZ

structure Result where
  book : Books
  saving : Nat
  moves : Nat
  calls : Nat
  scores : Nat
  peak : Nat

def loop (p : Prices) (d : Data) (b : Books) : Nat → Result
  | 0 => ⟨b,0,0,0,0,0⟩
  | n+1 =>
    let (act,tested) := step p b d
    match act with
    | .stop => ⟨b,0,0,1,tested,tested⟩
    | .change c gain =>
        let rest := loop p d c n
        ⟨rest.book,gain+rest.saving,rest.moves+1,rest.calls+1,tested+rest.scores,
          max tested rest.peak⟩

structure Valid (p : Prices) (b : Books) (ts : List Token) (fuel : Nat) (z : Result) : Prop where
  better : Improves p ts b z.book
  equality : objective p b ts = objective p z.book ts + z.saving
  descent : z.moves ≤ z.saving
  launched : z.moves ≤ z.calls
  stopped : z.calls ≤ z.moves+1
  bounded : z.calls ≤ fuel
  tests : z.scores ≤ 5406*z.calls
  live : z.peak ≤ 5406 ∧ z.peak ≤ z.scores
  stable : z.moves < fuel → Stationary p z.book ts

end RCompress.Deflate.Describe.Transpose.Iterate

namespace RCompress.Deflate.Describe.Transpose.Iterate
open RCompress.Deflate.Dynamic LZ

variable {b : Books} {ts : List Token} {h out : Bytes}

theorem verified (p : Prices) (path : Expands limits h ts out) (send : Sendable b ts) (n : Nat) :
    Valid p b ts n (loop p (counts b ts) b n) := by
  induction n generalizing b with
  | zero =>
    rw [loop]
    exact ⟨self _ send,rfl,by simp,by simp,by simp,by simp,by simp,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨act,cap⟩ := progress p path send
    rw [loop]
    cases decision : step p b (counts b ts) with
    | mk choice tested =>
      rw [decision] at act cap
      dsimp only at act cap
      cases choice with
      | stop =>
        exact ⟨self _ send,rfl,by simp,by simp,by simp,by simp,cap,⟨cap,Nat.le_refl _⟩,fun _ => act⟩
      | change c gain =>
        obtain ⟨better,eq,pos,saved,_⟩ := act
        have h := ih better.send
        rw [eq] at h
        obtain ⟨m,paid,le,lo,hi,small,tests,peak,stable⟩ := h
        dsimp only
        constructor
        · exact better.trans m
        · dsimp only;omega
        · dsimp only;omega
        · exact Nat.succ_le_succ lo
        · exact Nat.succ_le_succ hi
        · exact Nat.succ_le_succ small
        · dsimp only;omega
        · dsimp only;omega
        · exact fun h => stable (Nat.lt_of_succ_lt_succ h)

end RCompress.Deflate.Describe.Transpose.Iterate

namespace RCompress.Deflate.Describe.Transpose.Iterate
open RCompress.Deflate.Dynamic LZ

def settle (p : Prices) (b : Books) (ts : List Token) :=
  loop p (counts b ts) b (objective p b ts + 1)

variable {b : Books} {ts : List Token} {h out : Bytes}

theorem finish (p : Prices) (path : Expands limits h ts out) (send : Sendable b ts) :
    let r := settle p b ts
    Stationary p r.book ts ∧ r.moves ≤ objective p b ts ∧
    r.scores ≤ 5406*(objective p b ts + 1) := by
  have ok := verified p path send (objective p b ts + 1)
  have le := ok.descent
  have bound := ok.equality
  unfold settle
  exact ⟨ok.stable (by omega),by omega,
    Nat.le_trans ok.tests (Nat.mul_le_mul_left _ ok.bounded)⟩

theorem decrease (path : Expands limits h ts out) (send : Sendable b ts)
    {c : Joint.Choice} (got : Zeros.pick (batches (Joint.input b)) = some c) (n : Nat) :
    let r := loop (Joint.Raw c.fields) (counts b ts) b n
    wire r.book ts + r.saving ≤ wire b ts := by
  have h := verified (Joint.Raw c.fields) path send n
  have bound := after_search send got h.better
  rw [h.equality,Nat.add_sub_cancel_left] at bound
  exact bound

end RCompress.Deflate.Describe.Transpose.Iterate

namespace RCompress.Deflate.Describe.Transpose.Iterate
open RCompress.Deflate.Dynamic LZ Wire

attribute [local irreducible] Zeros.bits Zeros.pick Training.train loop

def tune (fuel : Nat) (ts : List Token) :=
  let b := Training.train ts
  match Zeros.pick (batches (Joint.input b)) with
  | none => Result.mk b 0 0 0 0 0
  | some x => loop (Joint.Raw x.fields) (counts b ts) b fuel

def output (b : Books) (ts : List Token) :=
  pack (true :: false :: true :: (Zeros.bits b ++ body b.ll b.dd ts))

def encode (fuel : Nat) (ts : List Token) := output (tune fuel ts).book ts

variable {ts : List Token} {h xs : Bytes}

theorem trained (ok : Expands limits h ts xs) : Sendable (Training.train ts) ts :=
  ⟨Training.counts _,Training.legal _,Training.trained ok⟩

theorem tuned (fuel : Nat) (ok : Expands limits h ts xs) :
    let r := tune fuel ts
    Sendable r.book ts ∧ wire r.book ts + r.saving ≤ wire (Training.train ts) ts ∧
      r.moves ≤ r.saving ∧ r.moves ≤ r.calls ∧ r.calls ≤ fuel ∧ r.scores ≤ 5406*r.calls ∧ r.peak ≤ 5406 := by
  have send := trained ok
  obtain ⟨c,got,_⟩ := base send.size send.legal
  simp only [tune,got]
  have h := verified (Joint.Raw c.fields) ok send fuel
  exact ⟨h.better.send,decrease ok send got fuel,h.descent,h.launched,h.bounded,h.tests,h.live.1⟩

theorem valid (fuel : Nat) (ok : Expands limits h ts xs) :
    Stream .complete 32768 h xs (encode fuel ts) := by
  have send := (tuned fuel ok).1
  let b := (tune fuel ts).book
  have good : HeaderSpec .complete b (Zeros.bits b) := by
    have h := Zeros.coder.ok b send.size send.legal
    simpa only [Zeros.coder] using h
  have block : Block .complete 32768 0 h true xs
      (true :: false :: true :: (Zeros.bits b ++ body b.ll b.dd ts)) :=
    .dynamic good
      ⟨_,body_encoding.mpr ⟨send.ready,rfl⟩,ok⟩
  exact (StreamBits.last block).pack

theorem amount (b : Books) (ts : List Token) :
    (output b ts).length = (wire b ts + 7)/8 := by
  rw [output,pack_length,wire,size]
  simp only [List.length_cons,List.length_append]
  omega

end RCompress.Deflate.Describe.Transpose.Iterate

namespace RCompress.Deflate.Describe.Transpose.Iterate
open RCompress.Deflate.Dynamic LZ Wire

attribute [local irreducible] Zeros.bits Zeros.pick Training.train loop

variable {ts : List Token} {h xs : Bytes}

theorem ordinary (ok : Expands limits h ts xs) :
    output (Training.train ts) ts = raw Zeros.coder ts := by
  rw [Describe.raw_eq _ ok]
  simp only [output,fields,Zeros.coder,List.cons_append]

theorem no_growth (fuel : Nat) (ok : Expands limits h ts xs) :
    (encode fuel ts).length + (tune fuel ts).saving/8 ≤ (raw Zeros.coder ts).length := by
  have h := (tuned fuel ok).2.1
  rw [← ordinary ok,encode,amount,amount]
  omega

theorem gzip (fuel : Nat) (source : Training.Source) (xs : Bytes) :
    Gzip.decode xs.length (Gzip.wrap {} xs (encode fuel (source.tokens [] xs))) = some xs :=
  Gzip.decode_iff.mpr ⟨Nat.le_refl _,(Gzip.wrap_spec Gzip.default_valid
    (valid fuel (source.valid _ _))).file⟩

theorem zlib (fuel : Nat) (source : Training.Source) (d : Option Bytes) (xs : Bytes) (level : Nat) :
    Zlib.decode d xs.length (Zlib.wrap d level xs
      (encode fuel (source.tokens (d.getD []) xs))) = some xs :=
  Zlib.decode_iff.mpr ⟨Nat.le_refl _,Zlib.wrap_valid level (valid fuel (source.valid _ _))⟩

end RCompress.Deflate.Describe.Transpose.Iterate

namespace RCompress.Deflate.Describe.Transpose.Iterate

def fixtures : List (String × Bytes) :=
  [("empty",[]),("one",[81]),("run",List.replicate 8192 97),
   ("cycle",(List.replicate 12 ((List.range 256).map UInt8.ofNat)).flatten),
   ("mixed",(List.range 512).flatMap fun i =>
     List.replicate (1+(11*i+i/3)%13) (UInt8.ofNat i)),
   ("ragged",(List.range 8192).map fun i => UInt8.ofNat ((i%19)*(i/29)+i/269))]

structure Cost where
  bytes : Nat
  rounds : Nat
  offers : Nat
  peak : Nat
  deriving DecidableEq, Repr

def Better (a b : Cost) :=
  a.bytes ≤ b.bytes ∧ a.rounds ≤ b.rounds ∧ a.offers ≤ b.offers ∧ a.peak ≤ b.peak ∧ a ≠ b

instance (a b : Cost) : Decidable (Better a b) := by unfold Better;infer_instance

def keep (xs : List Cost) (x : Cost) := xs.all fun y => decide (¬Better y x)

theorem efficient (xs : List Cost) (x : Cost) :
    x ∈ xs.filter (keep xs) ↔ x ∈ xs ∧ ¬∃ y ∈ xs, Better y x := by
  simp [keep,List.all_eq_true]

end RCompress.Deflate.Describe.Transpose.Iterate
