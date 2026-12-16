import RCompress.Formats.Zstd.Joint.EscapeWitness

namespace RCompress.Zstd.Joined.Stored.Gap.Witness
open LZ Wave Joint RCompress.Experiments.HeaderThreshold

theorem best_quote {p : Price} (legal : Attained machine.tariff r.work.domain
    r.width r.work.cap p) : Under (277,10) p := by
  obtain ⟨ts,route,cost,_,prog,tasks,ok,number⟩ := legal
  have low := (least route).1
  rw [exact_price.mp cost] at low
  have lower := Direct.Immediate.cheapest ok (Wave.size (prog.read route))
  have amount : Direct.Immediate.issues r.width r.source = 10 := facts.2.2.2.2.2.2.2.2.1
  rw [number] at lower
  exact ⟨low,Nat.le_trans (Nat.le_of_eq amount.symm) lower⟩

theorem bit_winner {xs : List Old} (ok : Answer machine.tariff r.work.domain
    r.width r.work.cap xs) {x : Old} (hit : x ∈ xs) :
    x.price = (277,10) ∧ x.tokens = fewerBits := by
  have real := ok.valid x hit
  have best := (ok.exact (p := x.price)).mp (List.mem_map.mpr ⟨_,hit,rfl⟩)
  have eq := (best.2 _ initial (best_quote best.1)).symm
  have score : BitPath.score x.tokens = x.price.1 :=
    exact_price.mp ⟨_,real.2.1,real.2.2.1⟩
  rw [eq] at score
  exact ⟨eq,(least real.1).2 score⟩

theorem plain : Wire.fee r .plain = (42,10) := by
  have h : (selectBlock true r.source).payload.length = 39 := facts.2.2.2.2.2.2.2.1
  rw [Wire.fee,Block.length,h]
  have issue : Direct.Immediate.issues r.width r.source = 10 := facts.2.2.2.2.2.2.2.2.1
  rw [issue]

theorem escaped {xs : List Old} (ok : Answer machine.tariff r.work.domain
    r.width r.work.cap xs) {p : Price} (hit : p ∈ whole r xs) : p = (48,10) := by
  obtain ⟨q,seen,rfl⟩ := List.mem_map.mp hit
  have inside := ((Project.order id).basic (choices r xs)).valid q seen
  rcases List.mem_cons.mp inside with eq|mem
  · rw [eq,plain];rfl
  obtain ⟨x,old,rfl⟩ := List.mem_map.mp mem
  have fewer := (bit_winner ok old).2
  have h : (selectBlock true r.source).payload.length = 39 := facts.2.2.2.2.2.2.2.1
  rw [revised,fewer,facts.2.2.2.1,h,ite_eq_right (Nat.lt_irrefl _),plain]
  rfl

theorem optimal : Project.Minimal (Wire.Available r) (41,10) := by
  refine ⟨.inr ⟨_,cheaper,by decide,rfl⟩,?_⟩
  rintro q (⟨b,raw,_,bytes,us,sched,num⟩|⟨p,ok,_,rfl⟩) le
  · have low := select_min raw true
    have cost := congrArg Prod.fst plain
    change (selectBlock true r.source).bytes.length = 42 at cost
    rw [cost,bytes] at low
    exact (Nat.not_lt_of_ge low (Nat.lt_of_le_of_lt le.1 (by decide))).elim
  · have ⟨low,time⟩ := minimum ok
    exact le.eq ⟨Nat.add_le_add_left low 3,time⟩

theorem failure (s : Provider) {xs : List Old} (ok : Answer machine.tariff
    r.work.domain r.width r.work.cap xs) :
    (47,10) ∈ (Wire.options s r).map (Wire.framed r) ∧ (47,10) ∉ whole r xs := by
  have kept := (Wire.frontier (s := s) wide room deep).mpr optimal
  obtain ⟨x,mem,eq⟩ := List.mem_map.mp kept
  refine ⟨List.mem_map.mpr ⟨x,mem,?_⟩,?_⟩
  · rw [Wire.framed,eq];rfl
  · intro hit
    have := escaped ok hit
    exact (by decide : (47,10) ≠ (48,10)) this

end RCompress.Zstd.Joined.Stored.Gap.Witness
