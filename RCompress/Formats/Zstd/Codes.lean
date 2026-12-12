import RCompress.Formats.Bands
import RCompress.Formats.Zstd.Sequences
import RCompress.Formats.Zstd.FSE.Appendix

namespace RCompress.Zstd.Seq
open Wire FSE

structure Triple (α : Type) where
  ll : α
  off : α
  ml : α
  deriving Repr, BEq, DecidableEq, Inhabited

abbrev Tables := Triple Table
abbrev States := Triple Nat

def defaults : Tables := ⟨llTable,ofTable,mlTable⟩

def litBands : List Band :=
  (List.range 16).map (fun i => ⟨i,i,0⟩) ++ [
    ⟨16,17,1⟩,⟨18,19,1⟩,⟨20,21,1⟩,⟨22,23,1⟩,⟨24,27,2⟩,⟨28,31,2⟩,
    ⟨32,39,3⟩,⟨40,47,3⟩,⟨48,63,4⟩,⟨64,127,6⟩,⟨128,255,7⟩,⟨256,511,8⟩,
    ⟨512,1023,9⟩,⟨1024,2047,10⟩,⟨2048,4095,11⟩,⟨4096,8191,12⟩,
    ⟨8192,16383,13⟩,⟨16384,32767,14⟩,⟨32768,65535,15⟩,⟨65536,131071,16⟩]

def matchBands : List Band :=
  (List.range 32).map (fun i => ⟨i+3,i+3,0⟩) ++ [
    ⟨35,36,1⟩,⟨37,38,1⟩,⟨39,40,1⟩,⟨41,42,1⟩,⟨43,46,2⟩,⟨47,50,2⟩,
    ⟨51,58,3⟩,⟨59,66,3⟩,⟨67,82,4⟩,⟨83,98,4⟩,⟨99,130,5⟩,⟨131,258,7⟩,
    ⟨259,514,8⟩,⟨515,1026,9⟩,⟨1027,2050,10⟩,⟨2051,4098,11⟩,⟨4099,8194,12⟩,
    ⟨8195,16386,13⟩,⟨16387,32770,14⟩,⟨32771,65538,15⟩,⟨65539,131074,16⟩]

theorem lit_valid : Band.check 0 131072 litBands = true := by decide +kernel
theorem match_valid : Band.check 3 131075 matchBands = true := by decide +kernel

def codes (q : Sequence) : States :=
  ⟨Band.find q.literals litBands, q.offset.log2, Band.find q.length matchBands⟩

def extras (q : Sequence) : Bits :=
  high q.offset.log2 (q.offset - 2^q.offset.log2) ++
    (Band.tailBits matchBands q.length).reverse ++ (Band.tailBits litBands q.literals).reverse

def readBand (table : List Band) (index : Nat) (bs : Bits) : Option (Nat × Bits) := do
  let b ← table[index]?
  let (n, tail) ← readHigh b.width bs
  if b.base + n ≤ b.last then some (b.base+n, tail) else none

variable {bs rest : Bits} {i n lo hi : Nat} {table : List Band}

theorem readBand_iff (ok : Band.check lo hi table = true) :
    readBand table i bs = some (n,rest) ↔
    lo ≤ n ∧ n < hi ∧ i = Band.find n table ∧ bs = (Band.tailBits table n).reverse ++ rest := by
  constructor
  · intro e
    obtain ⟨b,idx,more⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨⟨x,r⟩,got,done⟩ := Option.bind_eq_some_iff.mp more
    dsimp only at done
    split at done
    next le =>
      cases done
      obtain ⟨lower,upper,eq⟩ := Band.locate_back ok idx (Nat.le_add_right ..) le
      refine ⟨lower,upper,eq.symm,?_⟩
      rw [Band.tailBits,Band.selected_at (by rw [eq]; exact idx),Nat.add_sub_cancel_left]
      exact (readHigh_iff.mp got).2
    next => contradiction
  · rintro ⟨lower,upper,rfl,rfl⟩
    obtain ⟨b,idx,small,big,fit⟩ := Band.locate ok lower upper
    simp [readBand,idx,Band.tailBits,Band.selected_at idx,← high.eq_1,readHigh_emit fit,
      Nat.add_sub_of_le small,big]

def readExtras (sym : States) (bs : Bits) : Option (Sequence × Bits) := do
  let (o, bits) ← readHigh sym.off bs
  let (m, bits) ← readBand matchBands sym.ml bits
  let (l, rest) ← readBand litBands sym.ll bits
  return (⟨l, 2^sym.off + o, m⟩, rest)

theorem offset_bounds {x k : Nat} (h : x < 2^k) :
    (2^k + x).log2 = k := by
  have p := Nat.two_pow_pos k
  have low := (Nat.le_log2 (n := 2^k + x) (by omega)).mpr (Nat.le_add_right ..)
  have up := (Nat.log2_lt (n := 2^k + x) (k := k+1) (by omega)).mpr
    (by rw [Nat.pow_succ]; omega)
  omega

theorem offset_fit {x : Nat} (ok : 0 < x) :
    2^x.log2 ≤ x ∧ x - 2^x.log2 < 2^x.log2 := by
  have low := Nat.log2_self_le (Nat.ne_of_gt ok)
  have hi := Nat.lt_log2_self (n := x)
  rw [Nat.pow_succ] at hi
  omega

theorem readExtras_iff {q : Sequence} {sym : States} :
    readExtras sym bs = some (q,rest) ↔
      sized q ∧ 0 < q.offset ∧ sym = codes q ∧ bs = extras q ++ rest := by
  constructor
  · intro e
    obtain ⟨⟨x,r⟩,h,e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨⟨m,t⟩,hm,e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨⟨l,u⟩,hl,eq⟩ := Option.bind_eq_some_iff.mp e
    cases eq
    obtain ⟨lt,rfl⟩ := readHigh_iff.mp h
    obtain ⟨ml,mh,em,rfl⟩ := (readBand_iff match_valid).mp hm
    obtain ⟨_,lh,el,rfl⟩ := (readBand_iff lit_valid).mp hl
    have power := Nat.two_pow_pos sym.off
    refine ⟨by simp only [sized]; omega, Nat.add_pos_left power _, ?_, ?_⟩
    · simp only [codes,offset_bounds lt,← em,← el]
    · simp [extras,offset_bounds lt]
  · rintro ⟨⟨l,m,n⟩,pos,rfl,rfl⟩
    have ml (r : Bits) := (readBand_iff match_valid
      (bs := (Band.tailBits matchBands q.length).reverse ++ r) (rest := r)
      (i := Band.find q.length matchBands) (n := q.length)).mpr ⟨m,by omega,rfl,rfl⟩
    have ll (r : Bits) := (readBand_iff lit_valid
      (bs := (Band.tailBits litBands q.literals).reverse ++ r) (rest := r)
      (i := Band.find q.literals litBands) (n := q.literals)).mpr
      ⟨Nat.zero_le _,by omega,rfl,rfl⟩
    obtain ⟨low,fit⟩ := offset_fit pos
    simp only [readExtras,codes,extras,List.append_assoc,readHigh_emit fit,
      Option.bind_eq_bind,Option.bind_some,ml,ll,Option.pure_def,Nat.add_sub_of_le low]

end RCompress.Zstd.Seq
