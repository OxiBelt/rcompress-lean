import RCompress.Formats.Gzip.SubfieldValidation

namespace RCompress.Gzip.Subfields.Check

def cell (read : Nat → UInt8) (n j : Nat) :=
  read (4*j+1) ≠ 0 ∧ read (4*j+2) = 0 ∧ (n ≤ j+16320 → read (4*j+3) = 0)

instance (read : Nat → UInt8) (n j : Nat) : Decidable (cell read n j) := by
  unfold cell;infer_instance

def atByte (a : Bytes) (j : Nat) := a[j]?.getD 0

structure Dense (a : Bytes) (n : Nat) : Prop where
  size : a.length = 4*n
  every : ∀ j < n, cell (atByte a) n j

theorem jump {a : Bytes} {n : Nat} (ok : Dense a n) {k : Nat} (le : k ≤ n) :
    Dense (a.drop (4*k)) (n-k) := by
  constructor
  · rw [List.length_drop,ok.size,Nat.mul_sub]
  · intro j small
    have hit := ok.every (k+j) (by omega)
    simp only [cell,atByte,List.getElem?_drop,Nat.mul_add,← Nat.add_assoc] at hit ⊢
    exact ⟨hit.1,hit.2.1,fun h => hit.2.2 (by omega)⟩

theorem fields {a : Bytes} {n : Nat} (ok : Dense a (n+1)) :
    ∃ x y h tail, a = x::y::0::h::tail ∧ y ≠ 0 ∧ (n < 16320 → h = 0) := by
  have first := ok.every 0 (Nat.zero_lt_succ _)
  have len := ok.size
  rcases a with _|⟨u,_|⟨v,_|⟨l,_|⟨h,bs⟩⟩⟩⟩ <;>
    first | (simp only [List.length_cons,List.length_nil] at len;omega) | skip
  change v ≠ 0 ∧ l = 0 ∧ (n+1 ≤ 0+16320 → h = 0) at first
  exact ⟨u,v,h,bs,by rw [first.2.1],first.1,fun lt => first.2.2 (by omega)⟩

end RCompress.Gzip.Subfields.Check

namespace RCompress.Gzip.Subfields.Check

theorem sufficient (a : Bytes) (n : Nat) (ok : Dense a n) : accept a = true := by
  cases n with
  | zero =>
    have nil : a = [] := List.eq_nil_iff_length_eq_zero.mpr ok.size
    rw [nil];exact empty
  | succ n =>
    obtain ⟨x,y,h,bs,rfl,good,fixed⟩ := fields ok
    have room : 64*h.toNat ≤ n := by
      by_cases last : n < 16320
      · rw [fixed last];simp
      have := h.toNat_lt
      omega
    have charge : amount 0 h = 256*h.toNat := by simp [amount]
    have size := ok.size
    simp only [List.length_cons] at size
    apply (consume ..).mpr
    refine ⟨good,by omega,?_⟩
    have le : 1+64*h.toNat ≤ n+1 := by omega
    have next := jump ok le
    rw [show 4*(1+64*h.toNat) = 4+amount 0 h by omega,← List.drop_drop] at next
    exact sufficient (bs.drop (amount 0 h)) _ next
termination_by n
decreasing_by omega

end RCompress.Gzip.Subfields.Check

namespace RCompress.Gzip.Subfields.Check

def test (read : Nat → UInt8) (n j : Nat) :=
  if read (4*j+1) = 0 then false
  else if read (4*j+2) = 0 then
    if n ≤ j+16320 then read (4*j+3) == 0 else true
  else false

theorem test_iff (read : Nat → UInt8) (n j : Nat) :
    test read n j = true ↔ cell read n j := by
  unfold test cell
  by_cases endAt : n ≤ j+16320 <;> simp [endAt]

def inspect (a : Array UInt8) (n : Nat) :=
  decide (a.size = 4*n) &&
    (List.range n).all fun j => test (fun k => a[k]?.getD 0) n j

def adaptive (a : Array UInt8) :=
  if inspect a (a.size/4) then true else run a 0 a.size

theorem inspect_iff (a : Array UInt8) (n : Nat) : inspect a n = true ↔ Dense a.toList n := by
  simp only [inspect,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq,test_iff]
  constructor
  · rintro ⟨eq,all⟩;exact ⟨by simpa,fun j lt => by simpa [cell,atByte] using all j lt⟩
  · intro ok;exact ⟨by simpa using ok.size,fun j lt => by simpa [cell,atByte] using ok.every j lt⟩

theorem adaptive_eq (a : Bytes) : adaptive a.toArray = accept a := by
  rw [adaptive,List.size_toArray]
  split
  next good =>
    have ok := (inspect_iff ..).mp good
    exact (sufficient _ _ ok).symm
  · exact whole a

end RCompress.Gzip.Subfields.Check

namespace RCompress.Gzip.Subfields.Check
open Wire.Observation

def visible (n : Nat) :=
  (List.range n).map (fun j => 4*j+1) ++ (List.range n).map (fun j => 4*j+2) ++
  (List.range' (n-16320) (min n 16320)).map (fun j => 4*j+3)

theorem count_visible (n : Nat) :
    (visible n).length = 3*n-(n-16320) := by
  simp [visible];omega

theorem required_cell {j n : Nat} (h : j < n) :
    4*j+1 ∈ visible n ∧ 4*j+2 ∈ visible n ∧ (n ≤ j+16320 → 4*j+3 ∈ visible n) := by
  have mem := List.mem_range.mpr h
  unfold visible
  simp only [List.mem_append]
  refine ⟨.inl (.inl (List.mem_map_of_mem mem)),.inl (.inr (List.mem_map_of_mem mem)),?_⟩
  intro small
  right
  apply List.mem_map_of_mem
  exact List.mem_range'.mpr ⟨j-(n-16320),by omega,by rw [Nat.one_mul];omega⟩

theorem certificate {a : Bytes} {n : Nat} (ok : Dense a n) :
    Certificate accept a (visible n) := by
  intro b len same
  rw [sufficient a n ok]
  apply sufficient b n
  refine ⟨len.trans ok.size,?_⟩
  intro j lt
  obtain ⟨s,l,h⟩ := required_cell lt
  have control := ok.every j lt
  unfold cell at *
  simp only [atByte] at control ⊢
  rw [← same _ s,← same _ l]
  refine ⟨control.1,control.2.1,fun le => ?_⟩
  rw [← same _ (h le)]
  exact control.2.2 le

end RCompress.Gzip.Subfields.Check

namespace RCompress.Gzip.Subfields.Check
open Wire.Observation

def block : Subfield := ⟨0,1,[]⟩

def sample (n : Nat) := bytes (List.replicate n block)

theorem allowed_sample (n : Nat) : legal (List.replicate n block) := by
  intro x mem
  rw [(List.mem_replicate.mp mem).2]
  unfold Subfield.Valid block
  decide

theorem succ (n : Nat) : sample (n+1) = 0::1::0::0::sample n := by
  have fixed : Wire.little 2 0 = [0,0] := (Wire.leField_iff.mp (half 0 0)).2.symm
  rw [sample,List.replicate_succ,bytes_cons]
  change ([0,1] ++ Wire.little 2 0 ++ []) ++ sample n = _
  rw [fixed];rfl

theorem dense (n : Nat) : Dense (sample n) n := by
  induction n with
  | zero => exact ⟨rfl,by simp⟩
  | succ n ih =>
    rw [succ]
    constructor
    · simp only [List.length_cons,ih.size];omega
    · intro j small
      cases j with
      | zero => exact ⟨by change (1:UInt8) ≠ 0;decide,rfl,fun _ => rfl⟩
      | succ j =>
        have h := ih.every j (by omega)
        unfold cell at *
        simp only [atByte,show ∀ k : Nat, 4*j.succ+k = 4*j+k+4 from by intro;omega,
          List.getElem?_cons_succ] at h ⊢
        exact ⟨h.1,h.2.1,fun ok => h.2.2 (by omega)⟩

theorem minimum (n : Nat) : Certificate accept (sample n) (visible n) ∧
    ∀ s, Certificate accept (sample n) s → (visible n).length ≤ s.length := by
  refine ⟨certificate (dense n),?_⟩
  intro s yes
  have bound := lower (allowed_sample n) yes
  have loss := (missed (List.replicate n block)).1
  have len := (dense n).size
  unfold sample at len
  rw [len] at loss
  rw [List.length_replicate] at bound
  rw [count_visible]
  omega

theorem sharp : (sample 16383).length = 65532 ∧
    reads (sample 16383).toArray 0 (sample 16383).length = 49149 ∧
    (visible 16383).length = 49086 ∧
    Certificate accept (sample 16383) (visible 16383) := by
  have q := count (allowed_sample 16383)
  rw [List.length_replicate] at q
  exact ⟨(dense 16383).size,q,count_visible _,(minimum _).1⟩

end RCompress.Gzip.Subfields.Check

namespace RCompress.Gzip.Subfields.Check

def scatter (n seed : Nat) : Array UInt8 := Id.run do
  let mut a := (sample n).toArray
  for j in [:n-16320] do
    let b := (seed*(2*j+1)+j/7)%256
    a := a.set! (4*j+3) (UInt8.ofNat b)
  return a

theorem first_omission :
    (visible 16320).length = 48960 ∧
    (visible 16321).length = 48962 ∧
    (visible 16383).length = 49086 := by
  simp only [count_visible];decide

end RCompress.Gzip.Subfields.Check
