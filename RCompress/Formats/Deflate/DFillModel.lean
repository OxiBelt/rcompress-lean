import RCompress.Formats.Deflate.DTilesModel

namespace RCompress.Deflate.Describe.Pulse.Nines
open PrefixCode

def filler (n : Nat) :=
  let missing := 512-n
  if n = 0 then [1,1] else
  ((List.range 8).filterMap fun i =>
    if missing.testBit (8-i) then some (i+1) else none) ++
      if missing % 2 = 1 then [10,10] else []

def Closing (n : Nat) (xs : List Nat) :=
  xs.length ≤ 10 ∧ (n ≤ 22 → n+xs.length ≤ 30) ∧ xs ≠ [] ∧
  (∀ x ∈ xs, x ≠ 9 ∧ 0 < x ∧ x ≤ 15) ∧ used xs 15 + n*64 = 32768

theorem checked : ∀ n ∈ List.range 277, Closing n (filler n) := by
  unfold Closing
  decide +kernel

theorem valid {n : Nat} (lt : n ≤ 276) : Closing n (filler n) :=
  checked n (List.mem_range.mpr (by omega))

end RCompress.Deflate.Describe.Pulse.Nines

namespace RCompress.Deflate.Describe.Pulse.Nines
open PrefixCode

def place : List Bool → List Nat → List Nat
  | [],_ => []
  | true::bs,xs => 9 :: place bs xs
  | false::bs,[] => 0 :: place bs []
  | false::bs,x::xs => x :: place bs xs

structure Laid (bs : List Bool) (xs ys : List Nat) : Prop where
  mask : tags ys = bs
  max : ∀ k ∈ ys, k ≤ 15
  paid : used ys 15 = used xs 15 + bs.count true * 64

theorem place_law {bs : List Bool} {xs : List Nat} (room : xs.length ≤ bs.count false)
    (ok : ∀ k ∈ xs, k ≠ 9 ∧ 0 < k ∧ k ≤ 15) : Laid bs xs (place bs xs) := by
  induction bs generalizing xs with
  | nil =>
    have eq : xs = [] := by simpa using room
    subst xs;exact ⟨rfl,by simp [place],rfl⟩
  | cons b bs ih =>
    cases b with
    | true =>
      obtain ⟨mask,limited,done⟩ := ih (by simpa using room) ok
      rw [place]
      refine ⟨by rw [tags,List.map_cons];exact congrArg (true::·) mask,?_,?_⟩
      · exact List.forall_mem_cons.mpr ⟨by decide,limited⟩
      · rw [PM.contribution,done]
        simp
        omega
    | false =>
      cases xs with
      | nil =>
        obtain ⟨mask,limited,done⟩ := ih (xs := []) (by simp) ok
        rw [place]
        refine ⟨by rw [tags,List.map_cons];exact congrArg (false::·) mask,?_,?_⟩
        · exact List.forall_mem_cons.mpr ⟨by decide,limited⟩
        · rw [PM.contribution,done];simp
      | cons k xs =>
        obtain ⟨⟨diff,pos,le⟩,safe⟩ := List.forall_mem_cons.mp ok
        obtain ⟨mask,limited,done⟩ := ih (by simpa using room) safe
        rw [place]
        constructor
        · rw [tags,List.map_cons,beq_eq_false_iff_ne.mpr diff]
          exact congrArg (false::·) mask
        · exact List.forall_mem_cons.mpr ⟨le,limited⟩
        · rw [PM.contribution,done,PM.contribution]
          simp only [List.count_cons_of_ne (by decide : false ≠ true)]
          omega

def finish (bs : List Bool) := place bs (filler (bs.count true))

structure Complete (bs : List Bool) (ys : List Nat) : Prop where
  tag : tags ys = bs
  size : ys.length = bs.length
  fits : Fits ys 15
  full : used ys 15 = 32768
  live : 0 < width ys 0

theorem finish_law {bs : List Bool}
    (amount : bs.count true ≤ 276)
    (enough : bs.length = 286 ∨ (bs.length = 30 ∧ bs.count true ≤ 22)) :
    Complete bs (finish bs) := by
  obtain ⟨small,dd,nonempty,good,full⟩ := valid amount
  have room : (filler (bs.count true)).length ≤ bs.count false := by
    have := counts bs
    omega
  obtain ⟨tag,limited,fee⟩ := place_law room good
  have len : (finish bs).length = bs.length := by
    rw [← List.length_map (f := (· == 9))];exact congrArg List.length tag
  have usedAll := fee.trans full
  refine ⟨tag,len,⟨Nat.le_of_eq usedAll,limited⟩,usedAll,?_⟩
  unfold finish
  cases bs with
  | nil => simp at enough
  | cons b bs =>
    cases b with
    | true => change 0 < 9;decide
    | false =>
      cases h : filler ((false :: bs).count true) with
      | nil => contradiction
      | cons k rest =>
        rw [h] at good
        exact (good k (List.mem_cons_self ..)).2.1

end RCompress.Deflate.Describe.Pulse.Nines

namespace RCompress.Deflate.Describe.Pulse.Nines
open PrefixCode

def turn {α : Type} (k : Nat) (xs : List α) := xs.drop k ++ xs.take k

theorem same {α : Type} (k : Nat) (xs : List α) : (turn k xs).Perm xs := by
  unfold turn
  apply List.perm_append_comm.trans;rw [List.take_append_drop]

theorem unchanged {xs ys : List Nat} (perm : xs.Perm ys) (n : Nat) :
    used xs n = used ys n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [used,used,ih,perm.count_eq]

def assign (bs : List Bool) := turn 30 (finish (turn 256 bs))

structure LiteralSide (bs : List Bool) (ys : List Nat) : Prop where
  tag : tags ys = bs
  size : ys.length = 286
  fits : Fits ys 15
  full : used ys 15 = 32768
  live : 0 < width ys 256

theorem assign_ok {bs : List Bool} (size : bs.length = 286) (room : bs.count true ≤ 276) :
    LiteralSide bs (assign bs) := by
  have order := same 256 bs
  have n := order.length_eq.trans size
  obtain ⟨tagsEq,len,fits,all,live⟩ := finish_law
    (bs := turn 256 bs) (by rw [order.count_eq];exact room) (Or.inl n)
  let ys := finish (turn 256 bs)
  have shape : (ys.drop 30).length = 256 := by rw [List.length_drop,len,n]
  have perm : (assign bs).Perm ys := same 30 _
  have usedAll := (unchanged perm 15).trans all
  refine ⟨?_,perm.length_eq.trans (len.trans n),⟨Nat.le_of_eq usedAll,?_⟩,usedAll,?_⟩
  · have left : (bs.drop 256).length = 30 := by rw [List.length_drop,size]
    change tags (turn 30 ys) = bs
    change ys.map (· == 9) = _ at tagsEq
    rw [tags,turn,List.map_append,List.map_drop,List.map_take,tagsEq,turn,
      List.drop_left' left,List.take_left' left,List.take_append_drop]
  · exact fun k mem => fits.2 k (perm.mem_iff.mp mem)
  · change 0 < width (ys.drop 30 ++ ys.take 30) 256
    rw [width,List.getElem?_append_right (by omega),shape,Nat.sub_self,List.getElem?_take,
      ite_eq_left (by decide)]
    exact live

end RCompress.Deflate.Describe.Pulse.Nines

namespace RCompress.Deflate.Describe.Pulse.Nines.Row
open PrefixCode RCompress.Deflate.Dynamic

variable {x : Row}

theorem left_done (ok : x.Valid) : LiteralSide x.left (assign x.left) :=
  assign_ok (lengths ok).2.1 (room ok).1

theorem right_done (ok : x.Valid) : Complete x.right (finish x.right) :=
  finish_law (Nat.le_trans (room ok).2 (by decide)) (Or.inr ⟨(lengths ok).2.2,(room ok).2⟩)

def book (ok : x.Valid) : Books :=
  ⟨assign x.left,finish x.right,(left_done ok).fits,(right_done ok).fits⟩

theorem valid (ok : x.Valid) :
    CountsOK (book ok) ∧ Legal .complete (book ok).literals (book ok).distances := by
  have ll := left_done ok
  have dd := right_done ok
  refine ⟨?_,ll.live,.inr (.inl ll.full),.inr (.inl dd.full)⟩
  simp [CountsOK,book,ll.size,dd.size,(lengths ok).2.2]

theorem visible (ok : x.Valid) :
    stats (batches (Joint.input (book ok))) 9 = x.goal := by
  apply reconstruct ok
  rw [Joint.input,tags,List.map_append]
  change tags (assign x.left) ++ tags (finish x.right) = _
  rw [(left_done ok).tag,(right_done ok).tag,split]

theorem header (ok : x.Valid) :
    ∃ bits, write .complete (book ok) menu = some bits ∧ HeaderSpec .complete (book ok) bits :=
  write_exists (valid ok).1 (valid ok).2

theorem built (ok : x.Valid) :
    make .complete 286 (assign x.left ++ finish x.right) = some (book ok) := by
  have ll := (left_done ok).size
  have dd := (right_done ok).size.trans (lengths ok).2.2
  apply (make_iff (d := 30) (by rw [List.length_append,ll,dd])).mpr
  exact ⟨ll,dd,rfl,(valid ok).2⟩

end RCompress.Deflate.Describe.Pulse.Nines.Row

namespace RCompress.Deflate.Describe.Pulse.Nines
open Wire LZ PrefixCode RCompress.Deflate.Dynamic

def payload (b : Books) :=
  ((List.range 256).map UInt8.ofNat).filter fun byte => width b.literals byte.toNat == 9

def bytes (b : Books) (fields : Bits) :=
  pack (true :: false :: true :: (fields ++ body b.ll b.dd ((payload b).map Token.lit)))

theorem stream {b : Books} {fields : Bits} (head : HeaderSpec .complete b fields)
    (valid : Legal .complete b.literals b.distances) :
    Stream .complete 32768 [] (payload b) (bytes b fields) := by
  have ready : Ready b.ll b.dd ((payload b).map Token.lit) := by
    refine ⟨valid.1,?_⟩
    intro t mem
    obtain ⟨u,seen,rfl⟩ := List.mem_map.mp mem
    have h : width b.literals u.toNat = 9 := beq_iff_eq.mp (List.mem_filter.mp seen).2
    change 0 < width b.literals u.toNat
    rw [h];decide
  have block : Block .complete 32768 0 [] true (payload b)
      (true :: false :: true :: (fields ++ body b.ll b.dd ((payload b).map Token.lit))) :=
    .dynamic head ⟨_,body_encoding.mpr ⟨ready,rfl⟩,LZ.literals limits [] _⟩
  exact (StreamBits.last block).pack

theorem member {x : Row} (ok : x.Valid) :
    let b := Row.book ok
    ∃ fields, write .complete b menu = some fields ∧
      Gzip.decode (payload b).length (Gzip.wrap {} (payload b) (bytes b fields)) =
      some (payload b) := by
  obtain ⟨bits,got,head⟩ := Row.header ok
  exact ⟨bits,got,Gzip.decode_iff.mpr ⟨Nat.le_refl _,
    (Gzip.wrap_spec Gzip.default_valid (stream head (Row.valid ok).2)).file⟩⟩

end RCompress.Deflate.Describe.Pulse.Nines
