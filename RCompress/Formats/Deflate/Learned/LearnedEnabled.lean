import RCompress.Formats.Deflate.Learned.LearnedEmpty

namespace RCompress.Deflate.Learned.Reach
open LZ Wave Wave.Joint RCompress.Wire

def letters (b : Model) :=
  (List.range 256).any (fun i => decide (0 < PrefixCode.width b.books.literals i))

def copies (b : Model) (cap : Nat) :=
  offsets.any fun x => decide (x.base ≤ cap ∧ 0 < width b.books (symbol x.base))

theorem literal (b : Model) : letters b ↔ ∃ u, b.enabled (.lit u) := by
  simp only [letters,List.any_eq_true,List.mem_range,Model.enabled,decide_eq_true_eq]
  constructor
  · rintro ⟨i,hi,ok⟩
    exact ⟨UInt8.ofNat i,by rwa [UInt8.toNat_ofNat',Nat.mod_eq_of_lt hi]⟩
  · rintro ⟨u,ok⟩
    exact ⟨u.toNat,u.toNat_lt,ok⟩

theorem offsets_ok (b : Model) (cap : Nat) :
    copies b cap ↔ ∃ d, 1 ≤ d ∧ d ≤ 32768 ∧ d ≤ cap ∧ 0 < width b.books (symbol d) := by
  simp only [copies,List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨x,mem,bound,pos⟩
    have ok : offsets.all (fun t => decide (1 ≤ t.base ∧ t.base ≤ 32768)) := by decide +kernel
    have h := of_decide_eq_true (List.all_eq_true.mp ok x mem)
    exact ⟨x.base,h.1,h.2,bound,pos⟩
  · rintro ⟨d,pos,cap,fit,ok⟩
    obtain ⟨x,idx,lo,hi,_⟩ := Band.locate distances_valid pos (by omega)
    have same : symbol x.base = symbol d :=
      (Band.locate_back distances_valid idx (Nat.le_refl _) (by omega)).2.2
    exact ⟨x,List.mem_of_getElem? idx,by omega,by rwa [same]⟩

def allows (lit dist : Bool) (b : Model) (n : Nat) :=
  (lit && n == 1) || (dist && decide (3 ≤ n ∧ n ≤ 258 ∧ 0 < Quote.lengthPrice b n))

def active (b : Model) (cap : Nat) := allows (letters b) (copies b cap) b

def Possible (b : Model) (cap n : Nat) :=
  ∃ t, permitted b.books.ll b.books.dd (some t) ∧ Joint.fits cap t ∧ t.size = n

theorem exact (b : Model) (cap n : Nat) : active b cap n ↔ Possible b cap n := by
  simp only [active,allows,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    literal,offsets_ok,Quote.lengthPrice,Quote.positive]
  constructor
  · rintro (⟨⟨u,pos⟩,rfl⟩|⟨⟨d,pos,lim,cost,off⟩,lo,hi,len⟩)
    · rw [Model.enabled,decide_eq_true_eq] at pos
      exact ⟨.lit u,pos,rfl,rfl⟩
    · exact ⟨.copy d n,⟨lo,hi,pos,lim,len,off⟩,decide_eq_true cost,rfl⟩
  · rintro ⟨t,ok,fit,rfl⟩
    cases t with
    | lit u => exact .inl ⟨⟨u,decide_eq_true ok⟩,rfl⟩
    | copy d n =>
      obtain ⟨lo,hi,pos,lim,len,off⟩ := ok
      exact .inr ⟨⟨d,pos,lim,of_decide_eq_true fit,off⟩,lo,hi,len⟩

end RCompress.Deflate.Learned.Reach
