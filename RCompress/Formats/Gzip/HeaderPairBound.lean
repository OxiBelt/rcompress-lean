import RCompress.Formats.Gzip.HeaderCRCState

namespace RCompress.Gzip.Resume
open Wire

def Whole (xs : Bytes) := ∃ h, readHeader xs = some (h,[])

def Live (xs : Bytes) :=
  readHeader xs = none ∧ ∃ tail, Whole (xs++tail)

theorem present {xs : Bytes} :
    Whole xs ↔ ∃ h : Header, h.Valid ∧ xs = h.bytes := by
  simp only [Whole,read_iff,List.append_nil]

namespace Point

def header (p : Point) (extra name comment : Bytes) : Header :=
  ⟨p.base,p.part ++ extra,name,comment⟩

def rest (p : Point) (extra name comment : Bytes) :=
  extra ++ (name ++ (0 :: textBytes p.comment comment))

def finish (p : Point) (data : Bytes) :=
  data ++ CRC.Header.field (CRC.run p.state data)

def Right (p : Point) (extra name comment : Bytes) :=
  extra.length = p.n.val ∧ 0 ∉ name ∧ Text p.comment comment

variable {p : Point} {x y z xs tail : Bytes} {h : Header}

theorem valid (ok : p.Right x y z) : (p.header x y z).Valid := by
  obtain ⟨_,extra,name,comment⟩ := p.bits
  have len := p.extent_lt
  simp only [header,Header.Valid,p.legal,extra,Extra,name,comment,Text,List.length_append,
    ok.1,ok.2.1,not_false_eq_true,↓reduceIte,true_and]
  exact ⟨len,ok.2.2⟩

theorem spelling (len : x.length = p.n.val) (y z : Bytes) :
    (p.header x y z).bytes = p.opening ++ p.finish (p.rest x y z) := by
  obtain ⟨check,extra,name,comment⟩ := p.bits
  have eq : (p.header x y z).core = p.opening ++ p.rest x y z := by
    simp [Header.core,header,extra,name,comment,extraBytes,textBytes,p.image,
      extent,len,rest,List.append_assoc]
  rw [Header.bytes,Header.trailer,eq,CRC.digest4_eq,CRC.digest,CRC.append,reached,
    show (p.header x y z).base.flag 1 = true from check,ite_eq_left rfl,List.append_assoc]
  rfl

theorem split (ok : readCore (p.opening ++ xs) = some (h,tail)) :
    ∃ x y z, p.Right x y z ∧ h = p.header x y z := by
  obtain ⟨_,extra,name,comment⟩ := p.bits
  have cap : p.extent < 2^(8*2) := p.extent_lt
  simp only [readCore,parse,Option.bind_eq_bind,Option.bind_some,extra,readExtra,
    ↓reduceIte,readLittle_emit cap,name,comment] at ok
  obtain ⟨⟨bytes,a⟩,take,next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨len,eq⟩ := cut_iff.mp take
  have total : bytes.length = p.part.length+p.n.val := len
  have cut : bytes = p.part ++ xs.take p.n.val := by
    have head := congrArg (List.take bytes.length) eq
    rw [List.take_left,List.take_append,List.take_of_length_le (by omega : p.part.length ≤ bytes.length),
      show bytes.length-p.part.length = p.n.val by omega] at head
    exact head.symm
  rw [cut,List.length_append] at total
  simp only [Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq,text_iff] at next
  obtain ⟨n,_,⟨first,_⟩,c,_,⟨second,_⟩,rfl,_⟩ := next
  exact ⟨_,_,_,⟨Nat.add_left_cancel total,first,second⟩,by rw [cut];rfl⟩

theorem complete :
    Whole (p.opening++xs) ↔ ∃ x y z, p.Right x y z ∧ xs = p.finish (p.rest x y z) := by
  constructor
  · rintro ⟨h,ok⟩
    have word := (read_iff.mp ok).2
    rw [List.append_nil] at word
    have read : readCore (p.opening++xs) = some (h,h.trailer) :=
      core_iff.mpr ⟨(read_iff.mp ok).1,word⟩
    obtain ⟨x,y,z,valid,rfl⟩ := split read
    rw [spelling valid.1] at word
    exact ⟨_,_,_,valid,List.append_cancel_left word⟩
  · rintro ⟨x,y,z,ok,rfl⟩
    exact present.mpr ⟨_,valid ok,(spelling ok.1 y z).symm⟩

end Point
end RCompress.Gzip.Resume

namespace RCompress.Gzip.Resume.Point
open Wire

def price (p : Point) := p.n.val+3+p.comment.toNat

def payload (p : Point) (n : Nat) := p.rest p.fill (List.replicate n 65) []
def probe (p : Point) (n : Nat) := p.finish (p.payload n)

variable {p q : Point} {xs : Bytes}

theorem finish_size (p : Point) (xs : Bytes) : (p.finish xs).length = xs.length+2 := by
  simp [finish,CRC.Header.field]

theorem cost (p : Point) (n : Nat) : (p.probe n).length = p.price+n := by
  rw [probe,finish_size]
  unfold price payload rest
  cases p.comment <;> simp [textBytes,fill_length] <;> omega

theorem accepts (p : Point) (n : Nat) : Whole (p.opening ++ p.probe n) := by
  refine complete.mpr ⟨_,_,_,⟨p.fill_length,?_,?_⟩,rfl⟩
  · simp
  · simp [Text]

theorem pending (p : Point) : readHeader p.opening = none := by
  cases hit : readHeader p.opening with
  | none => rfl
  | some pair =>
    obtain ⟨h,tail⟩ := pair
    obtain ⟨ok,bytes⟩ := read_iff.mp hit
    have read : readCore (p.opening++[]) = some (h,h.trailer++tail) :=
      core_iff.mpr ⟨ok,by rw [List.append_nil,bytes,Header.bytes,List.append_assoc]⟩
    obtain ⟨x,y,z,valid,rfl⟩ := split read
    rw [spelling valid.1] at bytes
    have count := congrArg List.length bytes
    rw [List.length_append,List.length_append,finish_size] at count
    omega

theorem live (p : Point) : Live p.opening := ⟨p.pending,_,p.accepts 0⟩

theorem least (accept : Whole (p.opening++xs)) : p.price ≤ xs.length ∧
    (p.price = xs.length → xs[p.n.val]? = some 0) := by
  obtain ⟨data,name,comment,⟨len,_,_⟩,rfl⟩ := complete.mp accept
  have size : p.price + name.length ≤ (p.finish (p.rest data name comment)).length := by
    rw [finish_size]
    unfold price rest
    cases p.comment <;> simp [len,textBytes] <;> omega
  refine ⟨by omega,fun min => ?_⟩
  have nil := List.length_eq_zero_iff.mp (show name.length = 0 by omega)
  subst name
  simp only [finish,rest,List.nil_append,List.append_assoc,List.cons_append]
  rw [List.getElem?_append_right (by omega : data.length ≤ p.n.val),len,Nat.sub_self]
  rfl

theorem byte_before (pos : 0 < p.n.val) :
    (p.probe 0)[p.n.val-1]? = some 1 := by
  unfold probe finish payload rest
  simp only [List.append_assoc]
  rw [List.getElem?_append_left (by rw [fill_length];omega)]
  exact last_nonzero p pos

end RCompress.Gzip.Resume.Point

namespace RCompress.Gzip.Resume
open Wire

def Equivalent (a b : Bytes) := ∀ xs, Whole (a++xs) ↔ Whole (b++xs)

namespace Point
variable {p q : Point}

/-- Comparing shortest completions identifies the total remaining
    charge. The last byte of the longer opaque part then separates
    two equal-length cases with different terminator counts. -/
theorem structure_eq (same : Equivalent p.opening q.opening) :
    p.n = q.n ∧ p.comment = q.comment := by
  obtain ⟨one,f⟩ := least ((same _).mp (p.accepts 0))
  obtain ⟨two,g⟩ := least ((same _).mpr (q.accepts 0))
  rw [cost,Nat.add_zero] at one two f g
  have equal := Nat.le_antisymm two one
  have a := f equal.symm
  have b := g equal
  unfold price at equal
  cases x : p.comment <;> cases y : q.comment <;> simp [x,y] at equal ⊢
  · exact Fin.ext (by omega)
  · rw [show q.n.val = p.n.val-1 by omega,p.byte_before (by omega)] at a
    contradiction
  · rw [show p.n.val = q.n.val-1 by omega,q.byte_before (by omega)] at b
    contradiction
  · exact Fin.ext (by omega)

theorem field_unique (p : Point) (n : Nat) {a : Bytes}
    (whole : Whole (p.opening ++ (p.payload n ++ a))) :
    a = CRC.Header.field (CRC.run p.state (p.payload n)) := by
  let h := p.header p.fill (List.replicate n 65) []
  have good : h.Valid := valid ⟨p.fill_length,by simp,by simp [Text]⟩
  have word : h.bytes = p.opening ++ p.finish (p.payload n) := spelling p.fill_length _ _
  have shape : h.core = p.opening ++ p.payload n := by
    obtain ⟨_,extra,name,comment⟩ := p.bits
    simp [h,header,Header.core,extra,name,comment,extraBytes,textBytes,p.image,extent,
      payload,rest,fill_length,List.append_assoc]
  obtain ⟨b,ok,eq⟩ := present.mp whole
  have left : readCore (p.opening ++ (p.payload n ++ a)) = some (h,a) :=
    core_iff.mpr ⟨good,by rw [shape,List.append_assoc]⟩
  have right : readCore (p.opening ++ (p.payload n ++ a)) = some (b,b.trailer) :=
    core_iff.mpr ⟨ok,eq⟩
  rw [left,Option.some.injEq,Prod.mk.injEq] at right
  obtain ⟨rfl,rfl⟩ := right
  rw [Header.bytes,shape,finish,List.append_assoc] at word
  exact List.append_cancel_left (List.append_cancel_left word)

theorem distinguish (same : Equivalent p.opening q.opening) : p = q := by
  obtain ⟨n,kind⟩ := structure_eq same
  have congruent (count : Nat) :
      CRC.Header.field (CRC.run p.state (p.payload count)) =
      CRC.Header.field (CRC.run q.state (p.payload count)) := by
    have hit := (same _).mp (p.accepts count)
    have body : p.payload count = q.payload count := by
      simp only [payload,rest,fill,n,kind]
    rw [probe,finish,body] at hit
    rw [body]
    exact field_unique q count hit
  have size : (p.payload 2).length = (p.payload 0).length+2 := by
    have two := p.cost 2
    have zero := p.cost 0
    rw [probe,finish_size] at two zero
    omega
  have crc := CRC.Header.distinguish size (congruent 0) (congruent 2)
  cases p;cases q;rw [Point.mk.injEq];exact ⟨n,kind,crc⟩

end Point
end RCompress.Gzip.Resume

namespace RCompress.Gzip.Resume

def commentCode : Numbering Bool :=
  (Numbering.numbers 2 (by decide)).transform (fun x => decide (x.val = 1))
    (fun b => ⟨b.toNat,by cases b <;> decide⟩)
    (by decide +kernel) (by decide +kernel)

def pointCode : Numbering Point :=
  ((Numbering.numbers 65536 (by decide)).pair (commentCode.pair (Numbering.word 32))).transform
    (fun v => ⟨v.1,v.2.1,v.2.2⟩) (fun p => (p.n,p.comment,p.state))
    (fun _ => rfl) (fun _ => rfl)

/-- A strict prefix of the fixed header missing just the OS octet. -/
def short : Bytes := [31,139,8,0,0,0,0,0,0]

theorem short_done : Whole (short++[255]) :=
  present.mpr ⟨{},by simp [Header.Valid,Base.Valid,Base.flag,Extra,Text],by decide +kernel⟩

theorem short_live : Live short := ⟨by decide +kernel,_,short_done⟩

theorem separate (p : Point) : ¬Equivalent short p.opening := by
  intro same
  have len := (Point.least ((same _).mp short_done)).1
  rw [Point.price,List.length_singleton] at len
  omega

def witness : Option Point → Bytes
  | none => short
  | some p => p.opening

theorem live (x : Option Point) : Live (witness x) := by
  cases x with
  | none => exact short_live
  | some p => exact p.live

theorem distinguish {x y : Option Point} (eq : Equivalent (witness x) (witness y)) :
    x = y := by
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some p => exact False.elim (separate p eq)
  | some p =>
    cases y with
    | none => exact False.elim (separate p (fun a => (eq a).symm))
    | some q => exact congrArg some (Point.distinguish eq)

theorem count : pointCode.optional.count = 2^49+1 := by decide +kernel

/-- Only resolution of exact completion is required. Neither header
    metadata nor CRC values need be returned by the consumer. -/
def Sufficient {n : Nat} (save : Bytes → BitVec n) :=
  ∀ x y, Live x → Live y → save x = save y → Equivalent x y

theorem minimum {n : Nat} (save : Bytes → BitVec n) (same : Sufficient save) :
    50 ≤ n := by
  have need : pointCode.optional.count ≤ 2^n :=
    pointCode.optional.minimum (fun p => (save (witness p)).toNat)
      (fun p q eq => distinguish (same _ _ (live p) (live q) (BitVec.eq_of_toNat_eq eq))) _
      (fun p => (save _).isLt)
  rw [count] at need
  by_cases small : n ≤ 49
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) small;omega
  · omega

end RCompress.Gzip.Resume

namespace RCompress.Gzip.Resume.Point
open CRC

/-- Does a continuation of length k before its two checksum
    bytes produce the same checksum from either state? -/
def agree (p q : Point) (k : Nat) : Bool :=
  let delta := jump k (p.state ^^^ q.state)
  decide (lowWord 16 delta = 0#32)

def gap (p q : Point) :=
  let n := p.price-2
  if !p.agree q n then 0 else if !p.agree q (n+1) then 1 else 2

def Similar (p q : Point) := p.n = q.n ∧ p.comment = q.comment

variable {p q : Point} {xs : Bytes} {n : Nat}

theorem agree_iff : p.agree q xs.length ↔
    CRC.Header.field (run p.state xs) = CRC.Header.field (run q.state xs) := by
  simp only [agree,jump_eq,ticks_xor,Project.low_linear,decide_eq_true_eq,
    CRC.Header.observe_iff]
  constructor
  · intro eq
    have := congrArg (· ^^^ lowWord 16 (ticks (8*xs.length) q.state)) eq
    simpa only [BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero,BitVec.zero_xor] using this
  · intro eq
    rw [eq,BitVec.xor_self]

theorem symmetric (p q : Point) (n : Nat) : p.agree q n = q.agree p n := by
  rw [agree,agree,BitVec.xor_comm]

theorem unchanged (same : Similar p q)
    (accept : Whole (p.opening++xs)) (matchTag : p.agree q (xs.length-2)) :
    Whole (q.opening++xs) := by
  obtain ⟨x,y,z,ok,rfl⟩ := complete.mp accept
  rw [finish_size,Nat.add_sub_cancel] at matchTag
  refine complete.mpr ⟨x,y,z,?_,?_⟩
  · simpa only [Right,← same.1,← same.2] using ok
  · have body : p.rest x y z = q.rest x y z := by rw [rest,rest,same.2]
    rw [finish,finish,agree_iff.mp matchTag,body]

theorem payload_len (p : Point) (n : Nat) :
    (p.payload n).length = p.price-2+n := by
  have size := p.cost n
  rw [probe,finish_size] at size
  unfold price at *;omega

theorem recognizes (same : Similar p q) (n : Nat) :
    Whole (q.opening++p.probe n) ↔ p.agree q (p.price-2+n) := by
  constructor
  · intro yes
    have body : p.payload n = q.payload n := by simp only [payload,rest,fill,same.1,same.2]
    rw [probe,finish,body] at yes
    have eq := field_unique q n yes
    rw [← payload_len,agree_iff,body]
    exact eq
  · intro tag
    apply unchanged same (accepts p n)
    rwa [probe,finish_size,Nat.add_sub_cancel,payload_len]

theorem gap_bound (p q : Point) : p.gap q ≤ 2 ∧ CRC.levels (p.price-2+1) ≤ 17 := by
  rw [gap,CRC.levels_iff,price]
  have count := p.n.isLt
  have extra : p.comment.toNat ≤ 1 := by cases p.comment <;> decide
  split <;> try split
  all_goals omega

theorem gap_hit (same : Similar p q) (different : p ≠ q) :
    p.agree q (p.price-2+p.gap q) = false := by
  rw [gap]
  split
  next zero => simpa using zero
  next yes =>
    split
    next first => simpa using first
    have a : p.agree q (p.price-2) = true := by simpa using yes
    apply Bool.eq_false_iff.mpr
    intro b
    rw [← payload_len,agree_iff] at b
    rw [← Nat.add_zero (p.price-2),← payload_len,agree_iff] at a
    have c := CRC.Header.distinguish (by rw [payload_len,payload_len,Nat.add_zero]) a b
    obtain ⟨i,j⟩ := same
    cases p;cases q
    exact different (Point.mk.injEq .. |>.mpr ⟨i,j,c⟩)

theorem shorter (p q : Point) (small : n < p.gap q) :
    p.agree q (p.price-2+n) = true := by
  rw [gap] at small
  split at small
  · omega
  next first =>
    have a : p.agree q (p.price-2) = true := by simpa using first
    split at small
    · rw [show n = 0 by omega];exact a
    next second =>
      rcases (show n = 0 ∨ n = 1 by omega) with rfl|rfl
      · exact a
      · simpa using second

end RCompress.Gzip.Resume.Point

namespace RCompress.Gzip.Resume.Point
open CRC

/-- One displacement and two masks replace two independent jumps.
    The third outcome needs no jump beyond those masks. -/
def advance (p q : Point) :=
  let x := jump (p.price-2) (p.state ^^^ q.state)
  if lowWord 16 x = 0#32 then
    if lowWord 24 x = 0#32 then 2 else 1
  else 0

theorem delayed (x : Word) (same : lowWord 16 x = 0#32) :
    lowWord 16 (ticks 8 x) = 0#32 ↔ lowWord 24 x = 0#32 := by
  have empty (n : Nat) : lowWord n 0#32 = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp [low_bit]
  have pair := CRC.Header.span (x := x) (y := 0#32) (by decide : 8 ≤ 16)
  simpa only [same,ticks_zero,empty,true_and] using pair

theorem advance_eq (p q : Point) : p.advance q = p.gap q := by
  have next (n : Nat) (s : Word) :
      jump (n+1) s = ticks 8 (jump n s) := by
    rw [jump_eq,jump_eq,show 8*(n+1) = 8+8*n by omega,ticks_add]
  simp only [advance,gap,agree,next,Bool.not_eq_true',decide_eq_false_iff_not]
  split
  next yes => simp [delayed _ yes]
  next => simp

theorem jump_limit (p : Point) : CRC.levels (p.price-2) ≤ 17 := by
  have := (gap_bound p p).2
  rw [CRC.levels_iff] at this ⊢
  omega

end RCompress.Gzip.Resume.Point

namespace RCompress.Gzip.Resume.Point

def Separates (p q : Point) (xs : Bytes) :=
  ¬(Whole (p.opening++xs) ↔ Whole (q.opening++xs))

def Shortest (p q : Point) (xs : Bytes) :=
  Separates p q xs ∧ ∀ ys, Separates p q ys → xs.length ≤ ys.length

def earlier (p q : Point) :=
  p.price < q.price ∨ (p.price = q.price ∧ q.n.val < p.n.val)

instance (p q : Point) : Decidable (earlier p q) := by unfold earlier;infer_instance

def witness (p q : Point) : Bytes :=
  if earlier p q then p.probe 0
  else if earlier q p then q.probe 0
  else p.probe (p.advance q)

variable {p q : Point} {xs : Bytes}

theorem reverse (x : Shortest p q xs) : Shortest q p xs := by
  exact ⟨fun eq => x.1 eq.symm,fun ys bad => x.2 ys fun h => bad h.symm⟩

theorem cheap (le : p.price ≤ q.price) (split : Separates p q xs) :
    p.price ≤ xs.length := by
  by_cases h : Whole (p.opening++xs)
  · exact (least h).1
  · by_cases k : Whole (q.opening++xs)
    · exact Nat.le_trans le (least k).1
    · exact False.elim (split (iff_of_false h k))

theorem first_hit (comes : earlier p q) : Shortest p q (p.probe 0) := by
  have le : p.price ≤ q.price := by unfold earlier at comes;omega
  refine ⟨fun eq => ?_,fun ys hit => by rw [cost,Nat.add_zero];exact cheap le hit⟩
  obtain ⟨small,finish⟩ := least (eq.mp (p.accepts 0))
  rw [cost,Nat.add_zero] at small finish
  rcases comes with lt|⟨same,low⟩
  · omega
  · have diff : q.n.val = p.n.val-1 := by
      have one : p.comment.toNat ≤ 1 := by cases p.comment <;> decide
      have two : q.comment.toNat ≤ 1 := by cases q.comment <;> decide
      unfold price at same
      omega
    have endAt := finish same.symm
    rw [diff,byte_before (by omega)] at endAt
    contradiction

theorem pair_result (shape : Similar p q) (diff : p ≠ q) :
    Shortest p q (p.probe (p.advance q)) := by
  rw [advance_eq]
  have fees : p.price = q.price := by rw [price,price,shape.1,shape.2]
  constructor
  · intro eq
    have hit := (recognizes shape _).mp (eq.mp (p.accepts _))
    rw [gap_hit shape diff] at hit
    contradiction
  · intro ys split
    have le := cheap (Nat.le_of_eq fees) split
    rw [cost]
    by_cases yes : p.price+p.gap q ≤ ys.length
    · exact yes
    have enough : 2 ≤ p.price := by unfold price;omega
    have check := shorter p q (by omega : ys.length-p.price < p.gap q)
    rw [show p.price-2+(ys.length-p.price) = ys.length-2 by omega] at check
    refine False.elim (split ⟨fun h => unchanged shape h check,fun h => ?_⟩)
    exact unchanged ⟨shape.1.symm,shape.2.symm⟩ h (by rwa [symmetric])

theorem optimal (diff : p ≠ q) : Shortest p q (p.witness q) := by
  rw [witness]
  split
  next comes => exact first_hit comes
  next after =>
    split
    next comes => exact reverse (first_hit comes)
    next other =>
      apply pair_result _ diff
      unfold earlier price at after other
      cases a : p.comment <;> cases b : q.comment <;> simp [a,b] at after other <;>
        unfold Similar <;> rw [a,b] <;> simp <;> first | omega | apply Fin.ext;omega

end RCompress.Gzip.Resume.Point
