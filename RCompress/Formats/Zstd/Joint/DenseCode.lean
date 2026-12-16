import RCompress.Formats.Zstd.Joint.GroupSpace

namespace RCompress.Zstd.Joined.Stored.Compact.Layout
open LZ

def regular (i phase p s : Nat) (l : Option Nat) : Position :=
  ⟨i,.pending (phase/3) (phase%3) p false,⟨l,unroll i s⟩⟩

def rebuild (w i : Nat) (q : Place) : Position :=
  let x := q.data
  match q.group with
  | 0 => ⟨i,.raw,⟨Packed.recover x.lit,Kind.sequences.code (i/3) 0⟩⟩
  | 1 => ⟨i,.pending 0 x.phase x.run true,
      ⟨Packed.recover x.lit,Kind.sequences.code (i/3) 1⟩⟩
  | 2 => regular i x.phase 0 x.seq none
  | 3 => regular i x.phase x.run x.seq (some 0)
  | 4 => regular i x.phase (x.run+33537) x.seq (some 0)
  | r+5 => regular i x.phase x.run x.seq (some (w*r+x.lit+1))

variable {i w a b c l p : Nat} {u : Bool}

theorem restore_fields (bound : b < 3) (pos : 0 < c) (i p : Nat) (field : Option Nat) :
    regular i (3*a+b) p (fold i (Kind.sequences.code (i/3) c)) field =
      ⟨i,.pending a b p false,⟨field,Kind.sequences.code (i/3) c⟩⟩ := by
  rw [regular,invert pos]
  congr <;> omega

theorem inverse {s : Position} (ok : Possible u s) (w : Nat) :
    rebuild w s.prior (locate w s) = s := by
  obtain ⟨i,t,key⟩ := s
  obtain ⟨l,c,_,shape,eq⟩ := ok
  change key = classify u i l c at eq
  change Shape l c t at shape
  subst key
  cases t with
  | raw =>
    change c = 0 at shape
    subst c
    simp only [locate,classify,rebuild,Packed.inverse]
  | pending a b p last =>
    obtain ⟨_,hi,small,condition⟩ := shape
    cases last with
    | true =>
      have h : a = 0 ∧ c = 1 := condition
      simp only [locate,classify,rebuild,Packed.inverse,h.1,h.2]
    | false =>
      have pos : 0 < c := by simp at condition;omega
      simp only [locate,classify]
      cases hit : (litKind u).code i l with
      | none =>
        have z : p = 0 := by have := (Kind.special hit).1;omega
        subst p
        exact restore_fields hi pos _ _ _
      | some j =>
        cases j with
        | zero =>
          simp only
          split
          · exact restore_fields hi pos _ _ _
          next pHigh =>
            simp only [rebuild,Nat.sub_add_cancel (Nat.le_of_not_gt pHigh)]
            exact restore_fields hi pos _ _ _
        | succ j =>
          simp only [room,rebuild,Nat.div_add_mod]
          exact restore_fields hi pos _ _ _

theorem injective {x y : Position} {v : Bool} (width : 0 < w)
    (left : Possible u x) (right : Possible v y) (row : x.prior = y.prior) :
    placeRank w (locate w x) = placeRank w (locate w y) ↔ x = y := by
  constructor
  · intro eq
    have same := separated (range width left) (range width right) eq
    calc
      x = rebuild w x.prior (locate w x) := (inverse left w).symm
      _ = rebuild w y.prior (locate w y) := by rw [same,row]
      _ = y := inverse right w
  · intro eq;rw [eq]

end RCompress.Zstd.Joined.Stored.Compact.Layout
