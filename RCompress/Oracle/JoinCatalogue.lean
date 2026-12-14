import RCompress.Formats.Deflate.JoinPlay

namespace RCompress.Deflate.Splice.Align

def offer (x : Feature) (p : Phase) (a : Action) (tail : List Quote) :=
  tail.map ((advance x p a).prepend a)

/-- Complete recursive price and schedule oracle. -/
def catalogue (p : Phase) : List Feature → List Quote
  | [] => [halt p]
  | x::xs => (menu p.val).flatMap fun a =>
    let leg := advance x p a
    offer x p a (catalogue leg.toPhase xs)

variable {xs : List Chunk} {p : Nat} {u : Quote} {v : Bill} {out : List Piece}

theorem admitted (listed : u ∈ catalogue (residue p) (xs.map prepare)) :
    ∃ out v, play p xs u.commands = some (out,v) ∧ u.score = metric p v := by
  induction xs generalizing p u with
  | nil =>
    rw [List.map_nil,catalogue,List.mem_singleton] at listed
    subst u
    exact ⟨[],⟨p,0,0⟩,rfl,settle _⟩
  | cons x xs ih =>
    rw [List.map_cons,catalogue] at listed
    obtain ⟨a,valid,seen⟩ := List.mem_flatMap.mp listed
    obtain ⟨tail,mem,rfl⟩ := List.mem_map.mp seen
    rw [(lift x p a).1] at mem
    obtain ⟨out,v,reply,fee⟩ := ih mem
    rw [← (period p a).1] at valid
    refine ⟨pieces p a++x.data++out,v.pay (work x (endAt p (pieces p a))) (pieces p a).length,?_,?_⟩
    · simp only [Leg.prepend,play,valid,↓reduceIte,reply,Option.bind_eq_bind,
        Option.bind_some,Option.pure_def]
    · rw [Leg.prepend,fee];exact bill _ _ _ (lower reply)

theorem complete {acts : List Action} (ok : play p xs acts = some (out,v)) :
    Quote.mk (metric p v) acts ∈ catalogue (residue p) (xs.map prepare) := by
  induction xs generalizing p acts out v with
  | nil =>
    cases acts with
    | nil =>
      cases ok
      rw [List.map_nil,catalogue,List.mem_singleton,← settle]
      rfl
    | cons => contradiction
  | cons x xs ih =>
    cases acts with
    | nil => contradiction
    | cons a acts =>
      rw [play] at ok
      split at ok
      next valid =>
        obtain ⟨⟨out,v⟩,hit,done⟩ := Option.bind_eq_some_iff.mp ok
        cases done
        rw [List.map_cons,catalogue,← (period p a).1]
        refine List.mem_flatMap.mpr ⟨a,valid,?_⟩
        have inside := ih hit
        rw [← (lift x p a).1] at inside
        exact List.mem_map.mpr ⟨_,inside,by simp only [Leg.prepend,bill _ _ _ (lower hit)]⟩
      next => contradiction

theorem oracle (r : Dynamic.Rule) (p : Nat) (xs : List Chunk) (m : Metric) :
    (∃ ps v, Plan r compact p xs ps v ∧ m = metric p v) ↔
      ∃ u ∈ catalogue (residue p) (xs.map prepare), m = u.score := by
  constructor
  · rintro ⟨_,_,plan,rfl⟩
    obtain ⟨_,hit⟩ := found plan
    exact ⟨_,complete hit,rfl⟩
  · rintro ⟨_,mem,rfl⟩
    obtain ⟨_,_,hit,fee⟩ := admitted mem
    exact ⟨_,_,checked r hit,fee⟩

end RCompress.Deflate.Splice.Align
