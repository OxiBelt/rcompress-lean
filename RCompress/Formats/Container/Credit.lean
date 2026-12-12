import RCompress.Algorithms.ContainerBudget
import RCompress.Formats.Brotli.Resume.Credit

namespace RCompress.Container

/-- Backwards invariant. The currently active stream has a successful
    future using no more bytes than still declared across all chunks. -/
def Future (budget required : Nat) : Live → Prop
  | none => True
  | some a =>
    ∃ input out, (a.stream.cursor.feed (budget+a.stream.sent) input).finish = some out ∧
      out.length ≤ required+a.stream.sent

variable {p : Policy} {s : Brotli.Standard} {k pos n j need : Nat} {old next : Live}
    {bank : Bank} {codec : Codec} {kind : Kind} {bs out : Bytes}

theorem Stopped.future (done : Stopped old) (k need : Nat) : Future k need old := by
  cases old with
  | none => trivial
  | some a =>
    obtain ⟨out,hit,eq⟩ := done
    refine ⟨[],out,?_,by omega⟩
    obtain ⟨h,r,state,_,_⟩ := Brotli.Resume.end_iff.mp hit
    rw [Brotli.Resume.Cursor.feed,Wire.unpack_nil,List.append_nil,state]
    rw [Brotli.Resume.pump_none (s := .done _) (by rfl)]
    rwa [state] at hit

theorem Decode.reprice (ok : Decode p s bank pos kind old k bs codec next out)
    (future : Future (k-out.length) need next) (slack : Nat) :
    Future k (out.length+need) old ∧
    Decode p s bank pos kind old (out.length+need+slack) bs codec next out := by
  cases ok with
  | raw stop _ => exact ⟨stop.future _ _,.raw stop (by omega)⟩
  | @compressed codec ch n out dest link cut =>
    obtain ⟨extra,finalBytes,accept,len⟩ := future
    have cap := cut.amount
    have sent := cut.2.2.1
    change (dest.cursor.feed (k-out.length+dest.sent) extra).finish = some finalBytes at accept
    change finalBytes.length ≤ need+dest.sent at len
    rw [show k-out.length+dest.sent = k+ch.sent by omega] at accept
    have fits : finalBytes.length ≤ out.length+need+slack+ch.sent := by omega
    obtain ⟨safe,delivered⟩ := Brotli.Resume.Cursor.reprice cut.2.1 accept fits
    refine ⟨?_,.compressed link ⟨safe,delivered,cut.2.2⟩⟩
    rw [cut.consumed,← Brotli.Resume.Cursor.feed_append] at accept
    cases link with
    | brotli stop | shared stop _ => exact stop.future _ _
    | keep =>
      exact ⟨_,_,accept,by omega⟩

variable {v : Piece} {m t : Machine} {cs : List Located}

theorem Transition.reprice (h : Transition p s m k pos v t j)
    (future : Future j need t.live) (slack : Nat) :
    Future k (v.declared+need) m.live ∧
    Transition p s m (v.declared+need+slack) pos v t (need+slack) := by
  cases h with
  | pad =>
    simp only [Piece.declared,Nat.zero_add]
    exact ⟨future,.pad⟩
  | directory done => simp only [Piece.declared,Nat.zero_add];exact ⟨done.future _ _,.directory done⟩
  | footer done => simp only [Piece.declared,Nat.zero_add];exact ⟨done.future _ _,.footer done⟩
  | @item head raw _ _ _ _ dec collected =>
    have agree := dec.bounded.2
    obtain ⟨prior,same⟩ := dec.reprice future slack
    rw [Piece.declared,agree]
    have event := Transition.item (raw := raw) (h := head) (m := m) same collected
    rw [Nat.add_assoc,Nat.add_sub_cancel_left] at event
    rw [Nat.add_assoc]
    exact ⟨prior,event⟩

theorem Run.reprice (h : Run p s m k cs t j) (endOk : t.Final) (slack : Nat) :
    Future k (declared cs) m.live ∧ Run p s m (declared cs+slack) cs t slack := by
  induction h with
  | nil =>
    simp only [declared,List.map_nil,List.sum_nil,Nat.zero_add]
    exact ⟨endOk.1.future _ _,.nil⟩
  | cons step _ ih =>
    obtain ⟨ok,more⟩ := ih endOk
    obtain ⟨prior,event⟩ := step.reprice ok slack
    exact ⟨prior,.cons event more⟩

/-- Input-defined cost, with all resource bytes and metadata accounted
    for. This relation has no caller budget. -/
def Encodes (p : Policy) (s : Brotli.Standard) (xs : Bytes) (a : Archive) (total : Nat) :=
  ∃ frame state, Structure p.profile frame xs ∧
    Run p s {} total frame.entries state 0 ∧ state.Final ∧ state.exported = a

variable {xs : Bytes} {a b : Archive}

theorem Encodes.total (ok : Encodes p s xs a n) :
    ∃ f, Structure p.profile f xs ∧ n = declared f.entries := by
  obtain ⟨f,_,wire,steps,_⟩ := ok
  exact ⟨f,wire,by simpa using steps.balance⟩

theorem exact_credit : extract p s k xs = some a ↔
    ∃ total, Encodes p s xs a total ∧ total ≤ k := by
  rw [extract_iff]
  constructor
  · rintro ⟨f,finalState,slack,wire,run,ending,rfl⟩
    have chosen := (run.reprice ending 0).2
    rw [Nat.add_zero] at chosen
    exact ⟨_,⟨_,_,wire,chosen,ending,rfl⟩,by have := run.balance;omega⟩
  · rintro ⟨total,⟨f,state,wire,run,ending,rfl⟩,enough⟩
    have h := run.balance
    have padded := (run.reprice ending (k-total)).2
    rw [show declared f.entries+(k-total) = k by omega] at padded
    exact ⟨_,_,_,wire,padded,ending,rfl⟩

theorem monotone (ok : extract p s k xs = some a) (le : k ≤ j) : extract p s j xs = some a := by
  obtain ⟨total,word,small⟩ := exact_credit.mp ok
  exact exact_credit.mpr ⟨_,word,Nat.le_trans small le⟩

theorem Encodes.unique (left : Encodes p s xs a k) (right : Encodes p s xs b j) :
    k = j ∧ a = b := by
  obtain ⟨f,one,rfl⟩ := left.total
  obtain ⟨g,two,rfl⟩ := right.total
  have eq := Option.some.inj ((inspect_iff.mpr one).symm.trans (inspect_iff.mpr two))
  subst g
  have first := exact_credit.mpr ⟨_,left,Nat.le_refl _⟩
  have second := exact_credit.mpr ⟨_,right,Nat.le_refl _⟩
  exact ⟨rfl,Option.some.inj (first.symm.trans second)⟩

theorem threshold (valid : Encodes p s xs a n) :
    extract p s k xs = some a ↔ n ≤ k := by
  rw [exact_credit]
  constructor
  · rintro ⟨_,word,small⟩
    rwa [(valid.unique word).1]
  · exact fun enough => ⟨n,valid,enough⟩

end RCompress.Container
