import RCompress.Formats.Gzip.GFlagModel

namespace RCompress.Gzip.Subfields.Check

variable {s : List Nat} {i : Nat} {bs cs : Bytes} {x y l h : UInt8}

theorem second (yes : Forces s i (x::y::l::h::bs)) : i+1 ∈ s := by
  apply Classical.byContradiction
  intro missing
  have bad := yes (x::0::l::h::bs) rfl (by
    intro k mem
    rcases k with _|_|k
    · rfl
    · contradiction
    · rfl)
  exact ((consume ..).mp bad).1 rfl

theorem append {n : Nat} (size : n ≤ bs.length) (tail : Seen s (i+n) (bs.drop n) cs) :
    Seen s i bs (bs.take n ++ cs) := by
  intro k mem
  by_cases low : k < n
  · rw [List.getElem?_append_left (by rw [List.length_take];omega),
      List.getElem?_take,ite_eq_left low]
  · rw [List.getElem?_append_right (by rw [List.length_take];omega),
      List.length_take,Nat.min_eq_left size]
    have h := tail (k-n) (by rwa [show i+n+(k-n) = i+k by omega])
    rwa [List.getElem?_drop,show n+(k-n) = k by omega] at h

theorem all (yes : Forces s i (x::y::l::h::bs)) : All s i l h bs := by
  intro a b consistent
  have build (cs : Bytes) (same : Seen s (i+4) bs cs) (len : cs.length = bs.length) :
      amount a b ≤ cs.length ∧ accept (cs.drop (amount a b)) = true := by
    apply (And.right ((consume ..).mp (yes (x::y::a::b::cs) (by simp [len]) ?_)))
    intro k mem
    rcases k with _|_|_|_|k
    · rfl
    · rfl
    · exact congrArg some (consistent.1 mem)
    · exact congrArg some (consistent.2 mem)
    · exact same k (by rwa [show i+4+k = i+k.succ.succ.succ.succ by omega])
  have limit := (build bs (fun _ _ => rfl) rfl).1
  refine ⟨limit,?_⟩
  intro cs len agree
  have next := (build _ (append limit agree) (by
    rw [List.length_append,List.length_take,len,List.length_drop];omega)).2
  rwa [List.drop_left' (List.length_take_of_le limit)] at next

theorem forced : Forces s i (x::y::l::h::bs) ↔
    i+1 ∈ s ∧ y ≠ 0 ∧ All s i l h bs :=
  ⟨fun ok => ⟨second ok,((consume ..).mp (self ok)).1,all ok⟩,
    fun ok => enough ok.1 ok.2.1 ok.2.2⟩

end RCompress.Gzip.Subfields.Check

namespace RCompress.Gzip.Subfields.Check

variable {s : List Nat} {i : Nat} {bs : Bytes} {x y l h : UInt8}

theorem nonempty_second (yes : Forces s i bs) (live : 0 < bs.length) : i+1 ∈ s := by
  have le : 4 ≤ bs.length :=
    (positive (self yes)).resolve_left (by intro h;rw [h] at live;contradiction)
  rcases bs with _|⟨_,_|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩⟩ <;> first | exact second yes | simp at le

theorem high (yes : Forces s i (x::y::l::h::bs)) (free : i+3 ∉ s) :
    65280 + l.toNat ≤ bs.length := by
  have le := (all yes l 255 ⟨fun _ => rfl,fun h => False.elim (free h)⟩).1
  have eq : amount l 255 = l.toNat+65280 := rfl
  rw [eq] at le
  omega

theorem earlier (yes : Forces s i (x::y::l::h::bs)) (free : i+2 ∉ s) (pos : 0 < l.toNat) :
    i+4+amount l h ∈ s := by
  let alt := UInt8.ofNat (l.toNat-1)
  obtain ⟨cap,_⟩ := all yes l h ⟨fun _ => rfl,fun _ => rfl⟩
  obtain ⟨_,force⟩ := all yes alt h ⟨fun h => False.elim (free h),fun _ => rfl⟩
  have eq : amount alt h + 1 = amount l h := by
    have bound := l.toNat_lt
    simp only [amount,alt,UInt8.toNat_ofNat',show 2^8 = (256:Nat) by rfl,Nat.mod_eq_of_lt (by omega : l.toNat-1 < 256)]
    omega
  have control := nonempty_second force (by rw [List.length_drop];omega)
  rwa [show i+4+amount alt h+1 = i+4+amount l h by omega] at control

theorem later (yes : Forces s i (x::y::l::h::bs)) (free : i+2 ∉ s) (zero : l.toNat = 0) :
    i+4+amount l h+4 ∈ s := by
  obtain ⟨_,old⟩ := all yes l h ⟨fun _ => rfl,fun _ => rfl⟩
  obtain ⟨bound,next⟩ := all yes 3 h ⟨fun h => False.elim (free h),fun _ => rfl⟩
  have eq : amount 3 h = amount l h + 3 := by
    unfold amount
    rw [zero,show (3 : UInt8).toNat = 3 by rfl];omega
  have cap : 4 ≤ (bs.drop (amount l h)).length := by
    apply (positive (self old)).resolve_left
    intro empty
    have len := congrArg List.length empty
    rw [List.length_nil,List.length_drop] at len
    omega
  rw [List.length_drop] at cap
  have control := nonempty_second next (by rw [List.length_drop];omega)
  rwa [show i+4+amount 3 h+1 = i+4+amount l h+4 by omega] at control

end RCompress.Gzip.Subfields.Check

namespace RCompress.Gzip.Subfields.Check

def payment (s : List Nat) (i n : Nat) :=
  if i+2 ∈ s then i+2 else if n%256 = 0 then i+4+n+4 else i+4+n

def required (n : Nat) := if n < 65284 then 1 else 0

def highBill (i n : Nat) := if n < 65284 then [i+3] else []

def charges (s : List Nat) (i : Nat) : List Subfield → List Nat
  | [] => []
  | x::xs =>
    let n := (bytes (x::xs)).length
    (i+1) :: payment s i x.data.length :: (highBill i n ++ charges s (i+x.bytes.length) xs)

theorem alternatives (s : List Nat) (i n : Nat) :
    payment s i n = i+2 ∨
      (0 < n ∧ payment s i n = i+4+n) ∨ payment s i n = i+4+n+4 := by
  unfold payment
  split
  · exact Or.inl rfl
  · split <;> omega

theorem later_bound {s : List Nat} {i j : Nat} {xs : List Subfield}
    (seen : j ∈ charges s i xs) : i < j ∧ j ≠ i+4 := by
  induction xs generalizing i with
  | nil => contradiction
  | cons x xs ih =>
    simp only [charges,List.mem_cons,List.mem_append] at seen
    rcases seen with eq|eq|now|next
    · omega
    · have := alternatives s i x.data.length;omega
    · unfold highBill at now;split at now <;> simp at now;omega
    · have := ih next
      rw [size] at this
      omega

theorem unique (s : List Nat) (i : Nat) (xs : List Subfield) :
    (charges s i xs).Nodup := by
  induction xs generalizing i with
  | nil => exact .nil
  | cons x xs ih =>
    let suffix := charges s (i+x.bytes.length) xs
    have bound (j : Nat) (mem : j ∈ suffix) :
        i+4+x.data.length < j ∧ j ≠ i+4+x.data.length+4 := by
      have := later_bound (s := s) (i := i+x.bytes.length) (xs := xs) mem
      rwa [size,← Nat.add_assoc] at this
    have miss : i+3 ∉ suffix := by intro h;have := bound _ h;omega
    have intact : (highBill i (bytes (x::xs)).length ++ suffix).Nodup := by
      unfold highBill
      split
      · exact List.nodup_cons.mpr ⟨miss,ih _⟩
      · exact ih _
    have endAt (j : Nat) (mem : j ∈ highBill i (bytes (x::xs)).length ++ suffix) :
        j = i+3 ∨ (i+4+x.data.length < j ∧ j ≠ i+4+x.data.length+4) := by
      rcases List.mem_append.mp mem with h|h
      · unfold highBill at h;split at h <;> simp at h;exact Or.inl h
      · exact Or.inr (bound j h)
    have := alternatives s i x.data.length
    refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨?_,intact⟩⟩
    · intro hit
      rcases List.mem_cons.mp hit with eq|mem
      · omega
      · have := endAt _ mem;omega
    · intro hit
      have := endAt _ hit
      omega

end RCompress.Gzip.Subfields.Check

namespace RCompress.Gzip.Subfields.Check

variable {s : List Nat} {i : Nat} {bs : Bytes} {x y l h : UInt8}

theorem needed (yes : Forces s i (x::y::l::h::bs)) :
    payment s i (amount l h) ∈ s := by
  rw [payment]
  split
  next seen => exact seen
  next missing =>
    have low : amount l h % 256 = l.toNat := by
      rw [amount,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l.toNat_lt]
    split
    next none => exact later yes missing (low.symm.trans none)
    next pos => exact earlier yes missing (by omega)

theorem required_high (yes : Forces s i (x::y::l::h::bs)) :
    highBill i (x::y::l::h::bs).length ⊆ s := by
  intro j mem
  unfold highBill at mem
  split at mem
  next small =>
    rw [List.mem_singleton] at mem
    subst j
    apply Classical.byContradiction
    intro free
    have := high yes free
    simp only [List.length_cons] at small
    omega
  next => contradiction

theorem included {xs : List Subfield} (ok : legal xs) (force : Forces s i (bytes xs)) :
    charges s i xs ⊆ s := by
  induction xs generalizing i with
  | nil => simp [charges]
  | cons u us ih =>
    obtain ⟨head,rest⟩ := List.forall_mem_cons.mp ok
    obtain ⟨lo,hi,wire,n⟩ := components head.2
    have spell : bytes (u::us) = u.first::u.second::lo::hi::(u.data++bytes us) := by
      rw [bytes_cons,Subfield.bytes,wire];rfl
    rw [spell] at force
    have amountEq : amount lo hi = u.data.length := n.symm
    have pay := needed force
    rw [amountEq] at pay
    have high := required_high force
    rw [← spell] at high
    have suffix := (all force lo hi ⟨fun _ => rfl,fun _ => rfl⟩).2
    rw [amountEq,List.drop_left,Nat.add_assoc,← size] at suffix
    intro j mem
    simp only [charges,List.mem_cons,List.mem_append] at mem
    rcases mem with rfl|rfl|today|tomorrow
    · exact second force
    · exact pay
    · exact high today
    · exact ih rest suffix tomorrow

end RCompress.Gzip.Subfields.Check

namespace RCompress.Gzip.Subfields.Check
open Wire.Observation

def gaps : List Subfield → Nat
  | [] => 0
  | x::xs => (if (bytes (x::xs)).length < 65284 then 0 else 1) + gaps xs

theorem paid (s : List Nat) (i : Nat) (xs : List Subfield) :
    (charges s i xs).length + gaps xs = 3*xs.length := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    have h := ih (i+x.bytes.length)
    rw [charges,gaps,List.length_cons,List.length_cons,List.length_cons,List.length_append,highBill]
    split <;> simp only [List.length_cons,List.length_nil] <;> omega

theorem missed (xs : List Subfield) :
    gaps xs ≤ ((bytes xs).length-65280)/4 ∧ gaps xs ≤ xs.length := by
  induction xs with
  | nil => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | cons x xs ih =>
    rw [gaps,List.length_cons,bytes_cons,List.length_append,size]
    split <;> constructor <;> omega

variable {xs : List Subfield} {s : List Nat}

theorem lower (ok : legal xs) (cert : Certificate accept (bytes xs) s) :
    3*xs.length ≤ s.length + gaps xs := by
  have force := (origin (image ok)).mpr cert
  have le := (unique s 0 xs).length_le_of_subset (included ok force)
  rw [← paid s 0 xs]
  omega

theorem overhead (ok : Subfields.valid xs) (cert : Certificate accept (bytes xs) s) :
    reads (bytes xs).toArray 0 (bytes xs).length ≤ s.length + 63 := by
  rw [count ok.1]
  have := lower ok.1 cert
  have := (missed xs).1
  have := ok.2
  omega

theorem optimal (ok : legal xs) (small : (bytes xs).length < 65284)
    (cert : Certificate accept (bytes xs) s) :
    reads (bytes xs).toArray 0 (bytes xs).length ≤ s.length := by
  rw [count ok]
  have := lower ok cert
  have := (missed xs).1
  omega

end RCompress.Gzip.Subfields.Check

namespace RCompress.Gzip.Subfields.Check

def options (s : List Nat) (i : Nat) (a : UInt8) :=
  if i ∈ s then [a] else (List.range 256).map UInt8.ofNat

theorem allowed (s : List Nat) (i : Nat) (a b : UInt8) :
    b ∈ options s i a ↔ (i ∈ s → a = b) := by
  rw [options]
  split
  next h => simp [h,eq_comm]
  next no =>
    exact iff_of_true (List.mem_map.mpr ⟨b.toNat,List.mem_range.mpr b.toNat_lt,by simp⟩)
      (by simp [no])

def oracle (s : List Nat) (i : Nat) : Bytes → Bool
  | [] => true
  | _::y::l::h::bs =>
    decide (i+1 ∈ s ∧ y ≠ 0) &&
    (options s (i+2) l).all fun a =>
    (options s (i+3) h).all fun b =>
      decide (amount a b ≤ bs.length) && oracle s (i+4+amount a b) (bs.drop (amount a b))
  | _ => false
termination_by bs => bs.length
decreasing_by simp;omega

theorem verifies (s : List Nat) (i : Nat) (bs : Bytes) :
    oracle s i bs = true ↔ Forces s i bs := by
  rw [oracle.eq_def]
  split
  · exact iff_of_true rfl (stop i s)
  next x y l h body =>
    rw [forced]
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,allowed,
      All,Allowed]
    constructor
    · rintro ⟨⟨id,ok⟩,cases⟩
      refine ⟨id,ok,?_⟩
      intro a b agree
      obtain ⟨size,ok⟩ := cases a agree.1 b agree.2
      exact ⟨size,(verifies s _ _).mp ok⟩
    · rintro ⟨id,ok,cases⟩
      refine ⟨⟨id,ok⟩,?_⟩
      intro a low b high
      obtain ⟨size,ok⟩ := cases a b ⟨low,high⟩
      exact ⟨size,(verifies s _ _).mpr ok⟩
  next tail nonempty short =>
    refine iff_of_false (by decide) ?_
    intro assumed
    have length := positive (self assumed)
    subst_vars
    rcases bs with _|⟨_,_|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩⟩ <;> simp_all
    exact short _ _ _ _ _ rfl rfl rfl rfl rfl
termination_by bs.length
decreasing_by all_goals subst_vars;simp;omega

end RCompress.Gzip.Subfields.Check
