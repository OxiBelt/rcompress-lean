import RCompress.Formats.Deflate.BatchHeader

namespace RCompress.Deflate.Describe.Finite
open RCompress.Deflate.Dynamic Wire

def option (rule : Rule) (b : Books) (fields : List Nat) :=
  (estimate rule b fields).map fun n => (fields,n)

def search (rule : Rule) (b : Books) (lists : List (List Nat)) :=
  (lists.filterMap (option rule b)).minOn? Prod.snd

def write (rule : Rule) (b : Books) (lists : List (List Nat)) : Option Proposal := do
  let best ← search rule b lists
  describe rule b best.1

variable {rule : Rule} {b : Books} {fs : List Nat} {lists : List (List Nat)}
  {x : List Nat × Nat} {z : Proposal}

theorem included (mem : fs ∈ lists) (prior : prepare rule b fs = some z) :
    (fs,z.length) ∈ lists.filterMap (option rule b) :=
  List.mem_filterMap.mpr ⟨_,mem,by rw [option,unchanged,prior];rfl⟩

theorem emit (found : search rule b lists = some x) :
    ∃ y, write rule b lists = some y ∧ HeaderSpec rule b y.bits ∧
      y.bits.length = x.2 ∧ y.info.fields = x.1 := by
  obtain ⟨fs,_,paid⟩ := List.mem_filterMap.mp (List.minOn?_mem found)
  rw [option,← eval] at paid
  cases h : describe rule b fs with
  | none => rw [h] at paid;contradiction
  | some q =>
    rw [h] at paid
    cases paid
    have ok := sound h
    exact ⟨_,by rw [write,found];exact h,ok.1,ok.2⟩

theorem best (mem : fs ∈ lists) (prior : prepare rule b fs = some z) :
    ∃ y, write rule b lists = some y ∧ HeaderSpec rule b y.bits ∧ y.bits.length ≤ z.length := by
  have seen := included mem prior
  obtain ⟨y,got,ok,price,_⟩ := emit (List.minOn?_eq_some_minOn (List.ne_nil_of_mem seen))
  exact ⟨y,got,ok,by rw [price];exact List.apply_minOn_le_of_mem (f := Prod.snd) seen⟩

def bits (b : Books) := ((write .complete b menu).map Proposal.bits).getD []

theorem correct (count : CountsOK b) (legal : Legal .complete b.literals b.distances) :
    HeaderSpec .complete b (bits b) ∧ (bits b).length = (standard.encode b).length := by
  obtain ⟨z,hit,_,_⟩ := exists_best count legal
  obtain ⟨fs,mem,ok⟩ := List.mem_filterMap.mp (List.minOn?_mem hit)
  have seen := included mem ok
  have found := List.minOn?_eq_some_minOn (f := Prod.snd) (List.ne_nil_of_mem seen)
  obtain ⟨y,got,legalOut,len,fields⟩ := emit found
  have old := (chosen hit).2.1
  have upper := List.apply_minOn_le_of_mem (f := Prod.snd) seen
  have lower : z.length ≤ y.bits.length := by
    have mem' := List.minOn?_mem found
    obtain ⟨other,inside,charge⟩ := List.mem_filterMap.mp mem'
    rw [option,unchanged] at charge
    obtain ⟨k,paid,eq⟩ := Option.map_eq_some_iff.mp charge
    obtain ⟨v,ready,cost⟩ := Option.map_eq_some_iff.mp paid
    have rival : v ∈ menu.filterMap (prepare .complete b) := List.mem_filterMap.mpr ⟨_,inside,ready⟩
    have le : z.length ≤ v.length := by
      rw [Describe.best,List.minOn?_eq_some_minOn (f := Proposal.length) (List.ne_nil_of_mem rival)] at hit
      cases hit;exact List.apply_minOn_le_of_mem (f := Proposal.length) rival
    rw [len,← eq];exact cost ▸ le
  rw [bits,got,Option.map_some,Option.getD_some]
  refine ⟨legalOut,?_⟩
  simp only [standard,Describe.send,hit,Option.map_some,Option.getD_some,old]
  exact Nat.le_antisymm (Nat.le_trans (Nat.le_of_eq len) upper) lower

def coder : Coder := ⟨bits,fun _ count legal => (correct count legal).1⟩

theorem same {h out : Bytes} {ts : List LZ.Token}
    (valid : LZ.Expands limits h ts out) :
    Stream .complete 32768 h out (raw coder ts) ∧
    (raw coder ts).length = (Training.raw ts).length := by
  refine ⟨raw_ok coder valid,?_⟩
  rw [← same_size valid,size coder valid,size standard valid]
  have eq : (coder.encode (Training.train ts)).length =
      (standard.encode (Training.train ts)).length :=
    (correct (Training.counts ts) (Training.legal ts)).2
  rw [eq]

end RCompress.Deflate.Describe.Finite
