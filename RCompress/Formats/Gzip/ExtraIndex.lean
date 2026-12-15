import RCompress.Formats.Gzip.GIndexModel

namespace RCompress.Gzip.Subfields

def marks : List Subfield → List Nat
  | [] => []
  | x::xs => List.range 4 ++ (marks xs).map (x.bytes.length+·)

variable {xs ys : List Subfield} {j : Nat} {a b : Bytes}

theorem count_marks (xs : List Subfield) : (marks xs).length = 4*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [marks,List.length_append,List.length_map,List.length_range,ih,
      List.length_cons];omega

theorem marked (h : j ∈ marks xs) : j < (bytes xs).length := by
  induction xs generalizing j with
  | nil => contradiction
  | cons x xs ih =>
    rw [bytes_cons,List.length_append]
    rw [marks,List.mem_append,List.mem_range,List.mem_map] at h
    rcases h with lo|⟨i,hit,rfl⟩
    · rw [size];omega
    · have := ih hit;omega

theorem distinct (xs : List Subfield) : (marks xs).Nodup := by
  induction xs with
  | nil => simp [marks]
  | cons x xs ih =>
    rw [marks,List.nodup_append]
    refine ⟨List.nodup_range,?_,?_⟩
    · exact List.pairwise_map.mpr (List.Pairwise.imp (fun {i j} diff eq =>
        diff (Nat.add_left_cancel eq)) ih)
    · intro i lo j hit
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp hit
      rw [List.mem_range] at lo
      rw [size];omega

def directory (bs : Bytes) := (parse bs).map (List.map project)

theorem directory_iff {ds : List Descriptor} :
    directory a = some ds ↔ ∃ xs, legal xs ∧ a = bytes xs ∧ xs.map project = ds := by
  simp [directory,Option.map_eq_some_iff,exact,spelling,and_assoc]

theorem image (ok : legal xs) : directory (bytes xs) = some (xs.map project) :=
  directory_iff.mpr ⟨xs,ok,rfl,rfl⟩

def labels (x : Subfield) : Bytes :=
  [x.first,x.second]++Wire.little 2 x.data.length

theorem four (x : Subfield) : (labels x).length = 4 := by simp [labels]

theorem decomposition (x : Subfield) (xs : List Subfield) :
    bytes (x::xs) = labels x ++ (x.data++bytes xs) := by
  rw [bytes_cons,Subfield.bytes,labels,List.append_assoc]

theorem fixes (same : xs.map project = ys.map project) :
    Wire.Observation.Agree (marks xs) (bytes xs) (bytes ys) := by
  induction xs generalizing ys with
  | nil => intro i hit;contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq,project,Descriptor.mk.injEq] at same
      have labels_eq : labels x = labels y := by
        simp only [labels,same.1.1,same.1.2.1,same.1.2.2]
      have length_eq : x.bytes.length = y.bytes.length := by rw [size,size,same.1.2.2]
      intro j hit
      rw [marks,List.mem_append,List.mem_range,List.mem_map] at hit
      rcases hit with lo|⟨i,mem,rfl⟩
      · rw [decomposition,decomposition,labels_eq,
          List.getElem?_append_left (by rwa [four]),List.getElem?_append_left (by rwa [four])]
      · rw [bytes_cons,bytes_cons,List.getElem?_append_right (by omega),
          List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,← length_eq,
          Nat.add_sub_cancel_left]
        exact ih same.2 _ mem

end RCompress.Gzip.Subfields

namespace RCompress.Gzip.Subfields
open Wire.Observation

variable {xs : List Subfield} {bs : Bytes} {probed : List Nat}

theorem control (ok : legal xs) (length : bs.length = (bytes xs).length)
    (same : Agree (marks xs) (bytes xs) bs) :
    directory bs = some (xs.map project) := by
  induction xs generalizing bs with
  | nil =>
    have e : bs = [] := List.eq_nil_iff_length_eq_zero.mpr length
    rw [e];exact image ok
  | cons x xs ih =>
    obtain ⟨good,rest⟩ := List.forall_mem_cons.mp ok
    rw [marks,both] at same
    have label := first same.1
    rw [decomposition,← four x,List.take_left] at label
    have after := skip same.2
    rw [bytes_cons,List.drop_left] at after
    rw [bytes_cons,List.length_append] at length
    have passed := ih rest (bs := bs.drop x.bytes.length)
      (by rw [List.length_drop,length,Nat.add_sub_cancel_left]) after
    obtain ⟨ys,valid,tail,eq⟩ := directory_iff.mp passed
    let data := (bs.drop 4).take x.data.length
    have len : data.length = x.data.length := by
      rw [size] at length
      exact List.length_take_of_le (by rw [List.length_drop];omega)
    let y := {x with data := data}
    have enc : y.bytes = bs.take 4++data := by
      rw [← four x,← label]
      simp only [y,Subfield.bytes,len,labels]
    refine directory_iff.mpr ⟨y::ys,List.forall_mem_cons.mpr
      ⟨⟨good.1,by change data.length < _;rw [len];exact good.2⟩,valid⟩,?_,?_⟩
    · rw [bytes_cons,enc,← tail,size,List.append_assoc,← List.drop_drop]
      unfold data
      rw [List.take_append_drop,List.take_append_drop]
    · simp only [List.map_cons,eq,project,y,len]

theorem required (ok : legal xs) (cert : Certificate directory (bytes xs) probed) :
    marks xs ⊆ probed := by
  intro i mem
  refine necessary cert ?_
  intro eq
  rw [image ok] at eq
  obtain ⟨ys,_,wire,eq⟩ := directory_iff.mp eq
  have same := fixes eq.symm i mem
  rw [← wire] at same
  exact altered (marked mem) same

theorem certificate_iff (ok : legal xs) :
    Certificate directory (bytes xs) probed ↔ marks xs ⊆ probed := by
  refine ⟨required ok,?_⟩
  intro sub b length seen
  rw [image ok]
  exact control ok length (fun i mem => seen i (sub mem))

theorem minimum_reads (ok : legal xs) :
    Certificate directory (bytes xs) (marks xs) ∧
    probes (bytes xs).toArray 0 (bytes xs).length = (marks xs).length ∧
    ∀ probes, Certificate directory (bytes xs) probes → (marks xs).length ≤ probes.length := by
  refine ⟨(certificate_iff ok).mpr (fun _ h => h),?_,
    fun _ cert => (distinct xs).length_le_of_subset (required ok cert)⟩
  rw [exact_reads ok (tail := []) (by simp),count_marks]

end RCompress.Gzip.Subfields
