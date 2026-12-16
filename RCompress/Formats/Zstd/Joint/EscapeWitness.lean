import RCompress.Formats.Zstd.Joint.FrameRegret

namespace RCompress.Zstd.Joined.Stored.Gap.Witness
open LZ LZ.Wave LZ.Wave.Joint RCompress.Experiments.HeaderThreshold

def fast : List Token := common ++ [.copy 3 6,.copy 5 3]

def test (ts : List Token) :=
  decide (277 ≤ BitPath.score ts ∧ (BitPath.score ts = 277 → ts = fewerBits))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem unique : (LZ.enumerate Group.limits [] source).all test := by decide +kernel

theorem least {ts : List Token} (ok : Expands Group.limits [] ts source) :
    277 ≤ BitPath.score ts ∧ (BitPath.score ts = 277 → ts = fewerBits) :=
  of_decide_eq_true (List.all_eq_true.mp unique _ (LZ.mem_enumerate.mpr ok))

def r := Request.full source 64 4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem facts :
    Expands Group.limits [] fast source ∧ BitPath.score fast = 279 ∧
    (body fast).length = 38 ∧ (body fewerBits).length = 39 ∧
    Direct.Period.cost 4 131071 fewerBits = 10 ∧ Direct.Period.cost 4 131071 fast = 10 ∧
    Direct.Period.cost 4 131071 fewerBytes = 11 ∧
    (selectBlock true source).payload.length = 39 ∧
    Direct.Immediate.issues 4 source = 10 ∧ source.length = 39 := by
  rw [← LZ.decode_iff]
  decide +kernel

theorem room : r.source.length ≤ 131072 := by decide +kernel
theorem wide : 0 < r.width := by decide
theorem deep : r.work.Full := ⟨Nat.le_refl _,Nat.le_refl _⟩

theorem replay {ts : List Token} (ok : Expands Group.limits [] ts source)
    (cost : Direct.Period.cost 4 131071 ts = 10) :
    ∃ ops, Rebase.Program r.work.cap ts ops ∧
      ∃ tasks, Schedule [Direct.mode r.width] ops tasks ∧ tasks.length = 10 := by
  have program := Rebase.maximal ok (Rebase.window ok)
  have ⟨ready,price,_⟩ := Direct.optimal (Direct.live (program.read ok) wide)
  exact ⟨_,program,_,ready,price.trans ((Direct.Period.result ok wide _).symm.trans cost)⟩

theorem initial : Attained machine.tariff r.work.domain r.width r.work.cap (277,10) :=
  ⟨fewerBits,valid.1,exact_price.mpr RCompress.Experiments.HeaderThreshold.bits.1,replay valid.1 facts.2.2.2.2.1⟩

theorem cheaper : Physical r (38,10) :=
  ⟨fast,facts.1,facts.2.2.1,replay facts.1 facts.2.2.2.2.2.1⟩

theorem minimum {q : Price} (ok : Physical r q) : 38 ≤ q.1 ∧ 10 ≤ q.2 := by
  have m := Wire.plain_low ok
  have issue : Direct.Immediate.issues r.width r.source = 10 := facts.2.2.2.2.2.2.2.2.1
  rw [issue] at m
  refine ⟨?_,m⟩
  obtain ⟨ts,legal,len,_⟩ := ok
  have lower := (least legal).1
  have plain : (selectBlock true r.source).payload.length = 39 := facts.2.2.2.2.2.2.2.1
  by_cases small : (body ts).length < (selectBlock true r.source).payload.length
  · have := (known legal room).2 small;omega
  · omega

end RCompress.Zstd.Joined.Stored.Gap.Witness
