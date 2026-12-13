import RCompress.Cost.FrozenPlans

namespace RCompress.Brotli.Encode.Optimal
open Wire Write.Train

def noMore (x y : Candidate) := charge x.mode x.books x.packets ≤ charge y.mode y.books y.packets

theorem bits_le {a b : Candidate} (ok : noMore a b) (w n : Nat) :
    a.price w n ≤ b.price w n ∧ a.bytes w n ≤ b.bytes w n := by
  simp only [noMore,charge] at ok
  simp only [Candidate.price,Candidate.bytes,sizeBits]
  omega

theorem wire_le {a b : Candidate} {ps : List Phrase} (first : a.Suitable ps)
    (second : b.Suitable ps) (ok : noMore a b) (w n : Nat) :
    (a.put w n).length ≤ (b.put w n).length := by
  rw [Encode.size w n first,Encode.size w n second]
  exact (bits_le ok _ _).2

theorem literal_frame {x y : Plan} {ts : Trees} {ps : List Phrase} {mode : Config}
    {as bs : List Packet} {r t : Recent}
    (a : x.Ready mode.params as) (left : Schedule mode.params {} ps as r)
    (b : y.Ready mode.params bs) (right : Schedule mode.params {} ps bs t)
    (eq : key y = key x) (load : parseBooks mode x.books = some ts) :
    overhead y = overhead x := by
  have second := (same_books mode eq).trans load
  obtain ⟨_,_,one⟩ := recognized a left load
  obtain ⟨_,_,two⟩ := recognized b right second
  simp only [key,Prod.mk.injEq] at eq
  simp only [overhead,Entry.total,eq.1,eq.2.1,eq.2.2,one,two]

theorem optimized_by (solver : Engine) {ps : List Phrase} {initial : Candidate} {w : Nat}
    (width : legal w) (valid : ∀ q ∈ ps, Feasible w q)
    (base : initial.Suitable ps) :
    ∃ out, usingEngine solver initial.mode initial.books ps = some out ∧
      out.Suitable ps ∧ out.mode = initial.mode ∧ key out.books = key initial.books ∧
      noMore out initial ∧ ∀ y : Candidate, y.Suitable ps → y.mode = initial.mode →
        key y.books = key initial.books → noMore out y := by
  obtain ⟨⟨endState,route⟩,ready⟩ := base
  obtain ⟨ts,read,described,prices,_⟩ := recovered ready
  obtain ⟨allowed,cost,_⟩ := recognized ready route read
  have best := solver.optimal width valid initial.mode (freeze initial.mode ts) {}
  obtain ⟨a,found,le⟩ := best.cover _ allowed
  have done := best.sound a found
  obtain ⟨ok,equal,paid⟩ := retargeted ready route described prices done
  let out := Candidate.mk initial.mode a.packets (retarget initial.books ts (freeze initial.mode ts) a.packets)
  refine ⟨out,by simp [usingEngine,read,found,out],⟨done.1,ok⟩,rfl,equal,?_,?_⟩
  · change charge _ _ a.packets ≤ _
    rw [paid,cost];exact Nat.add_le_add_left le _
  · rintro ⟨mode,qs,plan⟩ ⟨⟨t,path⟩,books⟩ matchMode same
    change mode = initial.mode at matchMode;subst mode
    have size := literal_frame ready route books path same read
    have load := (same_books initial.mode same).trans read
    obtain ⟨other,bill,_⟩ := recognized books path load
    obtain ⟨item,hit,lower⟩ := best.cover _ other
    rw [found] at hit;cases hit
    change charge _ _ a.packets ≤ charge initial.mode plan qs
    rw [paid,bill,size];exact Nat.add_le_add_left lower _

theorem optimize {ps : List Phrase} {initial : Candidate} {w : Nat}
    (width : legal w) (valid : ∀ q ∈ ps, Feasible w q)
    (base : initial.Suitable ps) :
    ∃ out, refinePlan initial.mode initial.books ps = some out ∧
      out.Suitable ps ∧ out.mode = initial.mode ∧ key out.books = key initial.books ∧
      noMore out initial ∧ ∀ y : Candidate, y.Suitable ps → y.mode = initial.mode →
        key y.books = key initial.books → noMore out y :=
  optimized_by backward width valid base

def improve {w : Nat} (base : Pipeline w) : Pipeline w where
  solve ps := do
    let x ← base.solve ps
    refinePlan x.mode x.books ps
  valid width ps fit := by
    obtain ⟨x,first,suitable⟩ := base.valid width ps fit
    obtain ⟨y,second,result,_⟩ := optimize width fit suitable
    exact ⟨y,by simp [first,second],result⟩

end RCompress.Brotli.Encode.Optimal
