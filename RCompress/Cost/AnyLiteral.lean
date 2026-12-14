import RCompress.Cost.Nine

namespace RCompress.Deflate.Screen
open LZ Wire RCompress.Deflate.Dynamic

def isLit : Token → Bool
  | .lit _ => true
  | .copy .. => false

theorem rotate (ll dd : Alphabet) (a b : List Token) (t : Token) :
    (body ll dd (a++t::b)).length = (body ll dd (t::(a++b))).length := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    simp only [List.cons_append,body,List.length_append] at ih ⊢;omega

theorem single {b : Books} {ts : List Token} {hdr code : Bits}
    (ok : HeaderSpec .complete b hdr) (codeOk : BodySpec b.ll b.dd ts code)
    (few : ts.length ≤ 9) (lit : ts.any isLit) :
    (body fixedLL fixedD ts).length ≤ hdr.length+code.length := by
  obtain ⟨t,mem,kind⟩ := List.any_eq_true.mp lit
  obtain ⟨a,z,rfl⟩ := List.mem_iff_append.mp mem
  cases t with
  | copy => contradiction
  | lit x =>
    obtain ⟨ready,rfl⟩ := body_encoding.mp codeOk
    have move : Ready b.ll b.dd (.lit x::(a++z)) := by
      simp only [Ready,List.forall_mem_append,List.forall_mem_cons] at ready ⊢
      exact ⟨ready.1,ready.2.2.1,ready.2.1,ready.2.2.2⟩
    have len : (a++z).length ≤ 8 := by
      rw [List.length_append,List.length_cons] at few
      rw [List.length_append];omega
    rw [rotate fixedLL,rotate b.ll]
    exact leading ok (body_encoding.mpr ⟨move,rfl⟩) len

theorem firstLiteral {p : Limits} {ts : List Token} {xs : Bytes}
    (valid : Expands p [] ts xs) : ts = [] ∨ ts.any isLit := by
  cases ts with
  | nil => exact Or.inl rfl
  | cons t ts =>
    obtain ⟨_,_,run,_⟩ := expands_cons.mp valid
    cases t with
    | lit => exact Or.inr rfl
    | copy =>
      have lo := run.2.2.1
      have hi := run.2.2.2.1
      simp at hi;omega

end RCompress.Deflate.Screen
