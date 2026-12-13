import RCompress.Pipeline.MicroSignal

namespace RCompress.Brotli.Micro
open Wire Rolling

def Tail.dist (t : Tail) (b : Bank) :=
  reference t.env.context t.tables t.cats.distances b.recent t.cmd
    ⟨t.cats.literals,b.prior 1,b.prior 2,[]⟩

def pay (q : Nat) (t : Tail) (b : Bank) (a : Category) (op : Resume.Effect) (r : Bits) :=
  let x : Request := ⟨b,t.env,t.last,t.tables,{t.cats with distances := a},t.budget-op.length,op⟩
  if 2 ≤ t.env.window ∧ q ≤ b.tape.out.size+op.length then shipment x r
  else kick q (.outer x.immediate) r

def afterInsert (q : Nat) (t : Tail) (b : Bank) (bs : Bits) :=
  if t.budget = 0 then
    Signal.move (.outer (.body t.env b t.last t.tables t.cats 0)) bs
  else
    match (t.dist b).run bs with
    | none => .stop (.inner t b) bs
    | some ((v,a),r) =>
      match t.act b.size v with
      | none => .bad
      | some effect => pay q t b a effect r

variable {sent : Bytes} {t : Tail} {b : Bank} {h : History} {k : Nat} {bs r : Bits}
  {a : Category} {v : Reference} {op : Resume.Effect}

theorem dist_eq (ok : b.Valid (capacity t.env) sent h) : t.dist b = t.ref h := by
  rw [Tail.dist,Tail.ref,ok.2.2,ok.prior 1 (by unfold capacity;omega),
    ok.prior 2 (by unfold capacity;omega)]

theorem finishPhase {u : State} (done : t.remaining = 0)
    (grows : b.size ≤ u.stored.size) (le : r.length ≤ bs.length) :
    Drops (score k (.outer u) r) (score k (.inner t b) bs) := by
  simp only [Drops,score,Node.stored,Node.phase,done,↓reduceIte,Prod.lex_def];omega

theorem pay_ok (ok : b.Valid (capacity t.env) sent h)
    (fit : h.bytes.size+t.remaining+t.budget ≤ k) (done : t.remaining = 0)
    (nz : t.budget ≠ 0) (read : (t.ref h).run bs = some ((v,a),r))
    (used : t.act h.bytes.size v = some op) (q : Nat) :
    Correct k q sent (Future k (.inner t h) bs) (score k (.inner t b) bs) (pay q t b a op r) := by
  let x : Request := ⟨b,t.env,t.last,t.tables,{t.cats with distances := a},t.budget-op.length,op⟩
  obtain ⟨found,allowed,positive,short⟩ := checked used
  have next := ok.commit allowed
  have rel : Rel sent x.immediate (t.target h a op) := .body next
  have cap : (t.target h a op).demand ≤ k := by
    rw [Tail.target,Resume.Stage.demand,addSize h _ found];omega
  have eq : Future k (.inner t h) bs = Future k (.outer (t.target h a op)) r :=
    funext fun _ => fixed done nz read used (by omega) _
  have okStep : Drops (score k (.outer x.immediate) r) (score k (.inner t b) bs) := by
    apply finishPhase done _ (Grammar.consumed read)
    rw [ok.size,rel.size,Tail.target,Resume.Stage.produced,addSize h _ found];omega
  simp only [pay];split
  next defer =>
    have valid : x.Valid sent := ⟨defer.1,h,ok,allowed,positive⟩
    exact posted valid rel cap eq okStep (by simpa [x,Request.bundle,Bundle.size,generated] using defer.2)
  next => exact proceed (.outer rel cap) eq okStep q

theorem after_ok (ok : b.Valid (capacity t.env) sent h)
    (fit : h.bytes.size+t.remaining+t.budget ≤ k) (done : t.remaining = 0) (q : Nat) (bs : Bits) :
    Correct k q sent (Future k (.inner t h) bs) (score k (.inner t b) bs) (afterInsert q t b bs) := by
  rw [afterInsert,dist_eq ok,ok.size];split
  next zero =>
    exact ⟨⟨_,.outer (.body ok) (by simp [Resume.Stage.demand];omega),
      funext (fun _ => ends done zero (by omega) _)⟩,finishPhase done (Nat.le_refl _) (Nat.le_refl _)⟩
  next nz =>
    cases read : (t.ref h).run bs with
    | none => exact ⟨_,.inner ok fit,rfl,missing done nz read k⟩
    | some pair =>
      obtain ⟨⟨v,a⟩,r⟩ := pair
      dsimp only
      cases charge : t.act h.bytes.size v with
      | none => exact fun _ => rejected done nz read charge k _
      | some op => exact pay_ok ok fit done nz read charge q

end RCompress.Brotli.Micro
