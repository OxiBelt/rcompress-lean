import RCompress.Formats.Zstd.Reverse.SingleChoice

namespace RCompress.Zstd.Backward.Floor
open LZ Wave Wave.Joint RCompress.Zstd.Joined RCompress.Zstd.Quotient

variable {ts : List Token} {v : Bytes} {vs : List Nat} {r t : Repeats}

theorem uniform (ok : Wave.Alphabet.single v) :
    (selectBlock true v).payload.length ≤ 1 := by
  have eq : v = List.replicate v.length (v.headD 0) :=
    List.eq_replicate_of_mem (fun _ h => beq_iff_eq.mp (List.all_eq_true.mp ok _ h))
  unfold selectBlock
  split
  · exact Nat.le_refl _
  next no =>
    change v.length ≤ 1
    exact Nat.le_of_not_gt (fun long => no ⟨long,eq⟩)

theorem literals (legal : Expands Group.limits [] ts v)
    (ok : Realizes r (asks 0 ts) vs t) (small : v.length ≤ 131072)
    (low : (Search.serialize ts vs).length < (selectBlock true v).payload.length) :
    3 ≤ (Literals.store (Group.pool ts)).length := by
  have notSame : Wave.Alphabet.single v = false := by
    cases h : Wave.Alphabet.single v with
    | false => rfl
    | true =>
      have le := uniform h
      have len := bound legal ok small
      unfold leastBytes at len
      split at len <;> omega
  have diff : Wave.Alphabet.single (Group.pool ts) = false :=
    (Wave.Alphabet.mono legal).symm.trans notSame
  have many : 2 ≤ (Group.pool ts).length := by
    generalize Group.pool ts = pool at *
    cases pool with
    | nil => contradiction
    | cons x xs =>
      cases xs with
      | nil => simp [Wave.Alphabet.single] at diff
      | cons => simp
  rw [← Stored.closed legal,notSame,Stored.literalPrice,Stored.payload,Stored.header]
  simp only [Bool.false_eq_true,ite_false,literalHeader]
  repeat' first | omega | split

theorem early (legal : Expands Group.limits [] ts v)
    (ok : Realizes r (asks 0 ts) vs t) (short : v.length ≤ 9)
    (low : (Search.serialize ts vs).length < (selectBlock true v).payload.length) :
    (Search.serialize ts vs).length = (Stored.body ts).length := by
  have small : v.length ≤ 131072 := by omega
  have lit := literals legal ok small low
  have fits := permitted legal ok small low
  apply stable legal ok (by omega)
  unfold room capacity limit at fits
  omega

variable {a : Joined.Request} {p : Price}

theorem old (wide : 0 < a.width) (short : a.source.length ≤ 9)
    (ok : Search.Compare.full a p) :
    ∃ y, Stored.Wire.Available a y ∧ Under y p := by
  rcases ok with plain|⟨q,actual,small,rfl⟩
  · exact ⟨_,.inl plain,Nat.le_refl _,Nat.le_refl _⟩
  by_cases keep : q.1 < (selectBlock true a.source).payload.length
  · obtain ⟨ts,legal,vs,t,real,length,plan⟩ := actual
    have lower : (Search.serialize ts vs).length < (selectBlock true a.source).payload.length :=
      length.symm ▸ keep
    have eq := early legal real short lower
    have was : Stored.Physical a q := ⟨ts,legal,eq.symm.trans length,plan⟩
    exact ⟨_,.inr ⟨_,was,small,rfl⟩,Nat.le_refl _,Nat.le_refl _⟩
  · have ⟨plan,cost,_⟩ := Direct.Immediate.optimal wide a.source
    have raw : Stored.Wire.Available a (Stored.Wire.fee a .plain) :=
      .inl ⟨_,select_plain true a.source,select_valid _ (by omega),rfl,_,plan,cost⟩
    exact ⟨_,raw,by rw [Stored.Wire.fee,Block.length];dsimp;omega,
      Search.Wire.plain_low (q := q) (fun _ h => h) actual⟩

theorem same {base more : Price → Prop}
    (lift : ∀ {p}, base p → more p)
    (cover : ∀ {p}, more p → ∃ z, base z ∧ Under z p) :
    Project.Minimal more p ↔ Project.Minimal base p := by
  constructor
  · rintro ⟨possible,best⟩
    obtain ⟨z,ok,low⟩ := cover possible
    exact ⟨best z (lift ok) low ▸ ok,fun _ legal => best _ (lift legal)⟩
  · rintro ⟨possible,best⟩
    refine ⟨lift possible,?_⟩
    intro q ok low
    obtain ⟨z,legal,le⟩ := cover ok
    have eq := best z legal (le.trans low)
    exact low.eq (eq ▸ le)

theorem parity (joint : Search.Solver) (first : Stored.Provider)
    (wide : 0 < a.width) (short : a.source.length ≤ 9) (deep : a.work.Full) :
    p ∈ (Search.Wire.options joint (Search.Wire.fresh a)).map
        (Search.Wire.framed a) ↔
      p ∈ (Stored.Wire.options first a).map (Stored.Wire.framed a) := by
  have small : a.source.length ≤ 131072 := by omega
  rw [Search.Wire.frame_frontier wide small deep,Stored.Wire.frame_frontier wide small deep]
  apply same
  · rintro _ ⟨q,ok,rfl⟩
    exact ⟨_,Search.Compare.subset ok,rfl⟩
  · rintro _ ⟨q,ok,rfl⟩
    obtain ⟨z,legal,le⟩ := old wide short ok
    exact ⟨_,⟨z,legal,rfl⟩,Nat.add_le_add_left le.1 _,le.2⟩

end RCompress.Zstd.Backward.Floor
