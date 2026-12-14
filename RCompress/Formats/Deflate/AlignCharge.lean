import RCompress.Formats.Deflate.AlignReach
import RCompress.Cost.HeaderFloor

namespace RCompress.Deflate.Splice.Align
open Wire LZ

variable {r : Dynamic.Rule} {p : Nat} {xs : List Piece} {ts : List Token}

theorem silent {w : Nat} {h : Bytes} (ok : Emits r w h [] xs) : Parts r xs [] := by
  obtain ⟨t,path,valid⟩ := ok
  have := valid.progress
  rw [List.length_nil] at this
  rwa [← List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero this)]

theorem blank {a : Piece} (s : Spells r a []) (p : Nat) :
    Reach p (p+a.span p) 1 := by
  generalize eq : ([] : List Token) = ys at s
  cases s with
  | stored gap fields le =>
    apply room _ _ (by decide);simp [Piece.span];omega
  | fixed code =>
    rw [← eq] at code
    obtain ⟨_,rfl⟩ := body_encoding.mp code
    have eq : (body fixedLL fixedD []).length = 7 := by decide +kernel
    simp only [Piece.span,eq]
    exact ⟨by omega,.inl ⟨1,by decide,by omega,by omega⟩⟩
  | dynamic head code =>
    have := Dynamic.floor head code
    apply room _ _ (by decide)
    rw [Piece.span,List.length_append];omega

theorem allowed (path : Parts r xs ts) (no : ts = []) (p : Nat) :
    Reach p (endAt p xs) xs.length := by
  induction path generalizing p with
  | nil => exact refl p 0
  | @cons a xs ys zs one more ih =>
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp no
    rw [cons,List.length_cons,Nat.add_comm xs.length]
    exact (blank one p).chain (ih rfl _)

def ten : Piece := .fixed (body fixedLL fixedD [])
def raw : Piece := .stored [] []

theorem repeats (r : Dynamic.Rule) (n : Nat) : Parts r (List.replicate n ten) [] := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [List.replicate_succ]
    exact .cons (.fixed (body_encoding.mpr ⟨fixed_ready (.nil []),rfl⟩)) ih

theorem fixedPrice (p n : Nat) :
    endAt p (List.replicate n ten) = p+10*n := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,cons,ih,show ten.span p = 10 from rfl]
    omega

theorem rawPrice (p : Nat) : endAt p [raw] = p+35+padding (p+3) := by
  rw [cons,empty,raw,Piece.span,List.length_nil];omega

end RCompress.Deflate.Splice.Align
