import RCompress.Pipeline.MicroSignal

namespace RCompress.Brotli.Micro
open Wire Rolling

def existing (q : Nat) : Quota.Event → Signal
  | .pending (.pause s r) => .stop (.outer s) r
  | .pending (.more s r) => kick q (.outer s) r
  | .send x r => shipment x r

variable {sent : Bytes} {s t : Resume.Stage} {u v : State} {k q : Nat} {bs r : Bits}

theorem grown (ok : Rel sent u s) (go : advance k u bs = .more v r) :
    ∃ t, Rel sent v t ∧ t.demand ≤ k ∧ Future k (.outer s) bs = Future k (.outer t) r ∧
      Drops (score k (.outer v) r) (score k (.outer u) bs) := by
  have live : Working u := ⟨_,_,ok⟩
  obtain ⟨t,next,agree⟩ := Quota.more ok go
  have cap := (progressing live go).2.1
  have short := decrease live go
  refine ⟨t,next,by rwa [← next.demand],?_,?_⟩
  · funext xs
    have enough : (unpack xs).length%8 = 0 := by simp
    simp only [Future,result]
    rw [Resume.pump_append k s bs enough,Resume.pump_append k t r enough,agree]
  · simp only [Drops,score,Node.phase,Node.stored,Prod.lex_def,true_and] at short ⊢
    omega

theorem existing_ok (ok : Rel sent u s) (safe : s.demand ≤ k) (q : Nat) (bs : Bits) :
    Correct k q sent (Future k (.outer s) bs) (score k (.outer u) bs)
      (existing q (Quota.event k q u bs)) := by
  cases hit : Quota.event k q u bs with
  | send x r =>
    obtain ⟨valid,enough⟩ := Quota.ready ok hit
    obtain ⟨_,rel,cap,eq,smaller⟩ := grown ok (Quota.ordered hit)
    exact posted valid rel cap eq smaller enough
  | pending stage =>
    cases stage with
    | more v r =>
      obtain ⟨_,rel,cap,eq,smaller⟩ := grown ok (Quota.pending hit)
      exact proceed (.outer rel cap) eq smaller q
    | pause v r =>
      have live : Working u := ⟨_,_,ok⟩
      obtain ⟨rfl,rfl,eq⟩ := paused live (Quota.pending hit)
      refine ⟨_,.outer ok safe,rfl,?_⟩
      have h := tracked k ok bs live
      rw [eq] at h
      have same : Resume.pump k s bs = ⟨s,bs⟩ := by
        have state := ok.unique h.1
        have suffix := h.2
        exact ((congrArg (fun t => Resume.Cursor.mk t bs) state).trans
          (congrArg (Resume.Cursor.mk _) suffix)).symm
      have fix := Resume.pump_settled k s bs
      rw [same] at fix;exact fix

end RCompress.Brotli.Micro
