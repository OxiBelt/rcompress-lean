import RCompress.Formats.Zstd.Catalogue.Relabel.BodySegments
import RCompress.Formats.Zstd.Catalogue.Relabel.RelabelFrame

namespace RCompress.Zstd.Catalogue.Relabel

open Retarget.Archive

def eligible (p q : Policy) (f : Route) : Frame → Bool
  | .skip .. => true
  | .standard h _ _ =>
    f h.dictionary < 2^32 && h.window ≤ p.maxWindow && h.window ≤ q.maxWindow &&
      compatible p q h.dictionary (f h.dictionary)

def walk (p q : Policy) (f : Route) (upper : Nat) : Nat → Bytes → Option Bytes
  | 0,xs => if xs = [] then some [] else none
  | fuel+1,xs =>
    if xs = [] then some [] else do
      let (fr,tail) ← readWith upper xs
      if eligible p q f fr then
        return prefixBytes f fr xs ++ (← walk p q f upper fuel tail)
      else none

def fieldCost (f : Route) (fs : List Frame) := (fs.map (fee f)).sum

variable {p q : Policy} {f : Route} {fs : List Frame} {fr : Frame}
  {xs ys : Bytes} {upper fuel : Nat}

theorem permitted (ok : eligible p q f fr) : FieldFits f fr := by
  cases fr with
  | skip => trivial
  | standard => simp only [eligible,Bool.and_eq_true,decide_eq_true_eq] at ok;exact ok.1.1.1

theorem walkEq (syntaxOK : Series fs xs) (bound : xs.length ≤ upper)
    (enough : fs.length ≤ fuel) (ok : ∀ fr ∈ fs, eligible p q f fr) :
    ∃ ys, walk p q f upper fuel xs = some ys ∧ Series (fs.map (move f)) ys ∧
      ys.length + fieldCost id fs ≤ xs.length + fieldCost f fs := by
  induction syntaxOK generalizing fuel with
  | empty =>
    refine ⟨[],?_,.empty,Nat.le_refl _⟩
    cases fuel <;> simp [walk]
  | @cons fr fs front rest shape _ ih =>
    obtain ⟨one,more⟩ := List.forall_mem_cons.mp ok
    cases fuel with
    | zero => contradiction
    | succ n =>
      have limit := bound
      rw [List.length_append] at limit
      have ne : front++rest ≠ [] := List.ne_nil_of_length_pos (by
        rw [List.length_append]
        have := shape.progress
        omega)
      obtain ⟨z,got,syntaxZ,len⟩ := ih (fuel := n) (by omega) (by simpa using enough) more
      obtain ⟨head,cost⟩ := firstFrame f shape (permitted one) rest
      refine ⟨_,?_,Series.cons head syntaxZ,?_⟩
      · simp [walk,ne,readWith_eq bound,shape.read,one,got]
      · simp only [fieldCost,List.map_cons,List.sum_cons,List.length_append] at len ⊢
        omega

theorem walkValid (bound : xs.length ≤ upper) (hit : walk p q f upper fuel xs = some ys) :
    ∃ fs, Series fs xs ∧ ∀ fr ∈ fs, eligible p q f fr := by
  induction fuel generalizing xs ys with
  | zero =>
    rw [walk] at hit
    split at hit
    · subst xs;exact ⟨[],.empty,by simp⟩
    · contradiction
  | succ n ih =>
    rw [walk] at hit
    split at hit
    · subst xs;exact ⟨[],.empty,by simp⟩
    · obtain ⟨⟨fr,tail⟩,read,more⟩ := Option.bind_eq_some_iff.mp hit
      rw [readWith_eq bound] at read
      obtain ⟨front,shape,rfl⟩ := frame_iff.mp read
      rw [List.length_append] at bound
      dsimp only at more
      split at more
      next yes =>
        obtain ⟨_,go,_⟩ := Option.bind_eq_some_iff.mp more
        obtain ⟨fs,syntaxOK,ok⟩ := ih (by omega) go
        exact ⟨_,.cons shape syntaxOK,List.forall_mem_cons.mpr ⟨yes,ok⟩⟩
      next => contradiction

end RCompress.Zstd.Catalogue.Relabel
