import RCompress.Formats.Deflate.Learned.LearnedMinimal

namespace RCompress.Deflate.Learned.Seeded
open LZ Wave Wave.Joint RCompress.Wire RCompress.Deflate.Dynamic

def ll := [2,3,3] ++ List.replicate 253 0 ++ [2,2]
def table : Books := ⟨ll,[1],by decide +kernel,by decide +kernel⟩
def head := low 123 3944845607335007067975200918934731777

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem parsed : (readHeader .complete head).map (fun (b,r) => (b.literals,b.distances,r)) = some (ll,[1],[]) := by
  decide +kernel

theorem valid : HeaderSpec .complete table head := by
  have body := parsed
  have read : readHeader .complete head = some (table,[]) := by
    obtain ⟨⟨⟨ls,ds,left,right⟩,r⟩,code,eq⟩ := Option.map_eq_some_iff.mp body
    change (ls,ds,r) = (ll,[1],[]) at eq
    cases eq
    exact code
  obtain ⟨bs,cert,eq⟩ := header_iff.mp read
  rwa [eq,List.append_nil]

def studyBook : Model := ⟨table,head,valid⟩
def request := JointFixed.Request.full [0] [0,0,0] 7 4 1
def compressed := [Token.copy 1 3]
def plain := List.replicate 3 (Token.lit 0)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem prices : studyBook.bitCount compressed = 131 ∧ studyBook.bitCount plain = 134 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem product_size : (product studyBook request).length = 5 ∧
    oracle studyBook request = [(134,1),(131,3)] := by decide +kernel

def common : Bytes := [13,224,73,146,36,73,146,109,219,238,115,6,61,255,189]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem streams :
    studyBook.raw compressed = common ++ [87,4] ∧
    studyBook.raw plain = common ++ [23,32] := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem aligned : byteOracle studyBook request = [(17,1)] := by decide +kernel

theorem trade (q : Price) :
    Project.Minimal (BitPrice studyBook request request.work.domain) q ↔
    q = (134,1) ∨ q = (131,3) := by
  rw [← reference,product_size.2]
  simp

theorem rounded_trade (q : Price) :
    Project.Minimal (BytePrice studyBook request request.work.domain) q ↔ q = (17,1) := by
  rw [← oracle_byte,aligned,List.mem_singleton]


theorem literals_only {h out : Bytes} {ts : List Token}
    (legal : Expands limits h ts out) (short : out.length ≤ 2) :
    ts = out.map Token.lit := by
  induction legal with
  | nil => rfl
  | @cons h t ts first rest ok _ ih =>
    rw [List.length_append] at short
    have step := ih (by omega)
    cases t with
    | lit u =>
      change first = [u] at ok
      rw [step,ok]
      rfl
    | copy d n =>
      have len := ok.2.1
      have small : 3 ≤ n := ok.1.2.2.1
      omega

variable {b : Model} {r : Request} {dom : Domain} {p q : Price}

theorem uniform (short : r.source.length ≤ 2)
    (one : BitPrice b r dom p) (two : BitPrice b r dom q) :
    p.1 = q.1 := by
  obtain ⟨_,_,_,a,_⟩ := one
  obtain ⟨_,_,_,c,_⟩ := two
  rw [a.size.1,c.size.1,literals_only a.legal.1 short,literals_only c.legal.1 short]

theorem stable (short : r.source.length ≤ 2)
    (best : Project.Minimal (BitPrice b r dom) p) :
    Project.Minimal (BytePrice b r dom) (roundPrice p) := by
  refine ⟨rounded.mpr ⟨_,best.1,rfl⟩,?_⟩
  intro q seen le
  obtain ⟨z,valid,rfl⟩ := rounded.mp seen
  have eq := best.2 z valid ⟨Nat.le_of_eq (uniform short valid best.1),le.2⟩
  rw [eq]

theorem example_loss : Round.Lost studyBook request request.work.domain :=
  ⟨(131,3),(trade _).mpr (.inr rfl),fun h => by
    have bad := (rounded_trade _).mp h
    have := congrArg Prod.snd bad
    contradiction⟩

theorem sharp :
    (∀ b r dom, Round.Lost b r dom → 3 ≤ r.source.length) ∧
    ∃ b r, r.history.length = 1 ∧ r.source.length = 3 ∧ Round.Lost b r r.work.domain := by
  refine ⟨?_,studyBook,request,rfl,rfl,example_loss⟩
  rintro b r dom ⟨p,good,fail⟩
  exact Nat.le_of_not_gt (fun short => fail (stable (by omega) good))

end RCompress.Deflate.Learned.Seeded
