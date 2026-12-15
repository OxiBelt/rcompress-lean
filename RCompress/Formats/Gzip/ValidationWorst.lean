import RCompress.Formats.Gzip.ValidationTemplate

namespace RCompress.Gzip.Subfields.Check.Fan
open Wire.Observation

theorem last_probe (t : List Nat) (existsLarge : ∃ j ∈ t, 3 < j) :
    ∃ a j b, t = a ++ j::b ∧ 3 < j ∧ ∀ i ∈ b, i ≤ 3 := by
  induction t with
  | nil => simp at existsLarge
  | cons i t ih =>
    by_cases larger : ∃ j ∈ t, 3 < j
    · obtain ⟨a,j,b,eq,le,last⟩ := ih larger
      exact ⟨i::a,j,b,by rw [eq];rfl,le,last⟩
    · obtain ⟨j,mem,big⟩ := existsLarge
      have small : ∀ k ∈ t, k ≤ 3 := fun k belongs =>
        Nat.le_of_not_gt (fun gt => larger ⟨k,belongs,gt⟩)
      rcases List.mem_cons.mp mem with rfl|other
      · exact ⟨[],j,t,rfl,big,small⟩
      · exact False.elim (larger ⟨j,other,big⟩)

theorem same_path {p : Reader} {a b : Bytes} {pre post : List Nat} {j : Nat}
    (path : (p.run a).2 = pre ++ j::post) (same : Agree pre a b) :
    pre ++ [j] ⊆ (p.run b).2 := by
  induction pre generalizing p with
  | nil =>
    cases p with
    | done => contradiction
    | ask i next =>
      simp only [Reader.run,List.nil_append,List.cons.injEq] at path
      simp [Reader.run,path.1]
  | cons i pre ih =>
    cases p with
    | done => contradiction
    | ask k next =>
      simp only [Reader.run,List.cons_append,List.cons.injEq] at path
      obtain ⟨rfl,tail⟩ := path
      have first := same k (List.mem_cons_self ..)
      have agree : Agree pre a b := fun x mem => same x (List.mem_cons_of_mem _ mem)
      rw [Reader.run,← first,List.cons_append]
      exact List.cons_subset_cons _ (ih tail agree)

theorem forced_last {l : UInt8} {trace : List Nat} (all : sites l ⊆ trace)
    (size : trace.length = 767) :
    ∃ a j b, trace = a++j::b ∧ 3 < j ∧ j ∈ sites l ∧
      j ∉ a ∧ inner l ⊆ a++[j] := by
  have big : ∃ i ∈ trace, 3 < i := by
    refine ⟨nextAt 0 l 0+1,all (List.mem_append.mpr (.inr ?_)),by unfold nextAt;omega⟩
    exact List.mem_flatMap.mpr ⟨0,List.mem_range.mpr (by decide),by simp⟩
  obtain ⟨a,j,b,rfl,gt,small⟩ := last_probe trace big
  have gap : ¬sites l ⊆ a++b := by
    intro sub
    have le := (distinct l).length_le_of_subset sub
    rw [sites_count,List.length_append] at le
    rw [List.length_append,List.length_cons] at size
    omega
  have missing : ∃ i ∈ sites l, i ∉ a++b := by
    apply Classical.byContradiction
    intro h
    apply gap
    intro i hit
    by_cases yes : i ∈ a++b
    · exact yes
    · exact False.elim (h ⟨_,hit,yes⟩)
  obtain ⟨i,seen,miss⟩ := missing
  have eq : i = j := by
    have h := all seen
    simp only [List.mem_append,List.mem_cons] at h miss
    exact h.elim (fun l => False.elim (miss (.inl l))) fun r =>
      r.resolve_right fun m => miss (.inr m)
  subst i
  refine ⟨_,_,_,rfl,gt,seen,fun h => miss (List.mem_append.mpr (.inl h)),?_⟩
  intro k mem
  have pos := separate mem
  have h := all (List.mem_append.mpr (.inr mem))
  rcases List.mem_append.mp h with early|later
  · exact List.mem_append.mpr (.inl early)
  · rcases List.mem_cons.mp later with eq|low
    · exact List.mem_append.mpr (.inr (by simp [eq]))
    · exact False.elim (Nat.not_lt_of_ge (small k low) pos)

end RCompress.Gzip.Subfields.Check.Fan

namespace RCompress.Gzip.Subfields.Check.Fan

def giant (bs : Bytes) : List Subfield := [⟨0,1,bs⟩]

theorem peel {l : UInt8} {j : Nat} (big : 3 < j) (change : Sensitive (bytes (layout l 0)) j) :
    ∃ bs : Bytes, bs.length = amount l 255 ∧ accept (0::1::l::0::bs) ≠ true ∧
      ∀ k, k ≠ j → (bytes (layout l 0))[k]? = (0::1::l::0::bs : Bytes)[k]? := by
  obtain ⟨b,size,reject,eq⟩ := change
  rw [wire] at size eq
  have z := eq 0 (by omega)
  have y := eq 1 (by omega)
  have h := eq 2 (by omega)
  have x := eq 3 (by omega)
  rcases b with _|⟨a,_|⟨b,_|⟨c,_|⟨d,bs⟩⟩⟩⟩ <;> first | (simp at size;done) | skip
  simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,Option.some.injEq] at z y h x
  subst a;subst b;subst c;subst d
  simp only [List.length_cons,Nat.succ.injEq,payload_size] at size
  exact ⟨bs,by omega,reject,by rw [wire];exact eq⟩

theorem giant_valid {l : UInt8} (small : l.toNat ≤ 251) {bs : Bytes}
    (len : bs.length = amount l 255) :
    Subfields.valid (giant bs) ∧ bytes (giant bs) = 0::1::l::255::bs ∧
    (bytes (giant bs)).length = (bytes (layout l 0)).length := by
  have repr : [l,255] = Wire.little 2 bs.length := by
    rw [len]
    exact (Wire.leField_iff.mp (half l 255)).2
  have encoded : bytes (giant bs) = 0::1::l::255::bs := by
    rw [giant,bytes_cons,Subfield.bytes]
    change ([0,1] ++ Wire.little 2 bs.length ++ bs) ++ [] = _
    rw [← repr,List.append_nil]
    rfl
  rw [amount,show (255:UInt8).toNat = 255 from rfl] at len
  have size : (bytes (giant bs)).length = (bytes (layout l 0)).length := by
    rw [encoded,extent]
    simp only [List.length_cons];omega
  have valid : Subfields.valid (giant bs) := by
    refine ⟨?_,by rw [size,extent];omega⟩
    intro x mem
    have eq := List.mem_singleton.mp mem
    subst x
    exact ⟨by change (1:UInt8) ≠ 0;decide,by change bs.length < 65536;omega⟩
  exact ⟨valid,encoded,size⟩

theorem all_head {l : UInt8} {bs : Bytes} {s : List Nat}
    (small : l.toNat ≤ 251) (len : bs.length = amount l 255)
    (bad : accept (0::1::l::0::bs) ≠ true)
    (cert : Wire.Observation.Certificate accept (0::1::l::255::bs) s) :
    [1,2,3] ⊆ s := by
  have yes : accept (0::1::l::255::bs) = true := by
    rw [← (giant_valid small len).2.1]
    exact image (giant_valid small len).1.1
  have force := (origin yes).mpr cert
  have one : 1 ∈ s := second force
  have three : 3 ∈ s := mandatory yes (high_change _ _ _ _ bad) cert
  have two : 2 ∈ s := by
    by_cases paid : 2 ∈ s
    · exact paid
    have need := Landing.reserve force paid
    rw [len,amount] at need
    omega
  exact List.cons_subset.mpr ⟨one,List.cons_subset.mpr ⟨two,List.cons_subset.mpr ⟨three,List.nil_subset _⟩⟩⟩

end RCompress.Gzip.Subfields.Check.Fan

namespace RCompress.Gzip.Subfields.Check.Fan
open Wire.Observation

def Improves (l : UInt8) (p : Reader) :=
  p.Correct (bytes (layout l 0)).length ∧ (p.run (bytes (layout l 0))).2.length < 768

def Uniform (l : UInt8) (p : Reader) (loss : Nat) :=
  ∀ ys, Subfields.valid ys → (bytes ys).length = (bytes (layout l 0)).length →
    (p.run (bytes ys)).2.length ≤ 3*ys.length+loss

theorem alternative {p : Reader} {l : UInt8} (ok : l.toNat ≤ 251) (gain : Improves l p) :
    ∃ ys, Subfields.valid ys ∧ (bytes ys).length = (bytes (layout l 0)).length ∧
      ys.length = 1 ∧ 768 ≤ (p.run (bytes ys)).2.length := by
  obtain ⟨correct,less⟩ := gain
  obtain ⟨all,size,skip⟩ := payments ok correct (by rw [mass,UInt8.toNat_zero];exact less)
  obtain ⟨a,j,b,eq,gt,ask,fresh,paid⟩ := forced_last all size
  obtain ⟨bs,len,reject,near⟩ := peel gt (essential ok ask)
  obtain ⟨legal,wire,same⟩ := giant_valid ok len
  refine ⟨giant bs,legal,same,rfl,?_⟩
  have fix : Agree a (bytes (layout l 0)) (bytes (giant bs)) := by
    intro i seen
    have ne : i ≠ j := fun h => fresh (h ▸ seen)
    have diff : i ≠ 3 := by
      intro high
      apply skip
      rw [eq]
      exact List.mem_append.mpr (.inl (high ▸ seen))
    rw [near _ ne,wire]
    rcases i with _|_|_|_|i <;> first | rfl | contradiction
  have interior : inner l ⊆ (p.run (bytes (giant bs))).2 :=
    fun _ mem => same_path eq fix (paid mem)
  have cert := observation correct same
  have head : [1,2,3] ⊆ (p.run (bytes (giant bs))).2 := by
    rw [wire] at cert ⊢
    exact all_head ok len reject cert
  have nd : ([1,2,3] ++ inner l).Nodup := by
    refine List.nodup_append.mpr ⟨by simp,nodup l,?_⟩
    intro u front v behind
    have := separate behind
    simp at front
    omega
  have many := nd.length_le_of_subset (List.append_subset.mpr ⟨head,interior⟩)
  rw [List.length_append,size_inner] at many
  exact many

theorem uniform_lower {p : Reader} {l : UInt8} {loss : Nat}
    (ok : l.toNat ≤ 251) (gain : Improves l p) (limit : Uniform l p loss) : 765 ≤ loss := by
  obtain ⟨ys,valid,same,one,expensive⟩ := alternative ok gain
  have := limit ys valid same
  omega

end RCompress.Gzip.Subfields.Check.Fan
