import RCompress.Cost.ZstdReach
import RCompress.Formats.Zstd.SequenceNeed

namespace RCompress.Zstd
open LZ

namespace Need

/-- A sufficient equality on *content*. Changing the seed length alone
    can preserve successful execution without preserving a single byte. -/
def agrees (a : Need) (c d : Context) : Prop :=
  retain a.seed c.dictionary = retain a.seed d.dictionary

variable {a b : Need} {c d : Context}

theorem agrees_join (same : (a.join b).agrees c d) : a.agrees c d ∧ b.agrees c d := by
  unfold agrees at *
  have smaller (k : Nat) (le : k ≤ (a.join b).seed) :
      retain k c.dictionary = retain k d.dictionary := by
    have := congrArg (retain k) same
    rwa [Context.shrink le,Context.shrink le] at this
  exact ⟨smaller _ (Nat.le_max_left ..),smaller _ (Nat.le_max_right ..)⟩

theorem agrees_copy {h frag : Bytes} {n : Nat}
    (same : (atMatch h.length n).agrees c d) (copy : Copy (c.dictionary ++ h) n frag) :
    Copy (d.dictionary ++ h) n frag := by
  have e : (atMatch h.length n).seed = n-h.length := by
    unfold atMatch
    split <;> simp only <;> omega
  unfold agrees at same
  rw [e] at same
  have cut (xs : Bytes) :
      retain (n-h.length+h.length) (xs ++ h) = retain (n-h.length) xs ++ h := by
    unfold retain
    rw [List.length_append,Nat.add_sub_add_right,
      List.drop_append_of_le_length (Nat.sub_le ..)]
  have le : n ≤ n-h.length+h.length := by omega
  rw [← copy_retain le,cut,same,← cut,copy_retain le] at copy
  exact copy

end Need

namespace Footprint

variable {a : Footprint} {c d : Context} {r t : Repeats} {h pool out : Bytes}
  {qs : List Sequence}

theorem transfer (got : probe h.length r pool.length qs = some a)
    (run : Executes c r h pool qs out t) (ok : a.need.fits d) (same : a.need.agrees c d) :
    Executes d r h pool qs out t := by
  induction run generalizing a with
  | last => exact .last ..
  | @next r h lits pool q qs part rest s t size len tr _ n copy _ ih =>
    obtain ⟨u,b,tr',_,_,_,more,rfl⟩ := cons_iff.mp got
    have eq := (resolve_iff.mpr tr').symm.trans (resolve_iff.mpr tr)
    cases eq
    obtain ⟨access,tailOk⟩ := Need.join_fits.mp ok
    obtain ⟨head,tail⟩ := Need.agrees_join same
    have allow := (Need.match_fits.mp access).2
    rw [List.length_append,len,Nat.add_sub_cancel_left] at more
    rw [List.append_assoc] at copy
    refine .next size len tr allow n ?_ (ih (a := b) ?_ tailOk tail)
    · rw [List.append_assoc]
      refine Need.agrees_copy ?_ copy
      rwa [List.length_append,len]
    · rwa [List.length_append,List.length_append,len,n]

theorem exact_transfer (got : probe h.length r pool.length qs = some a)
    (run : Executes c r h pool qs out t) (same : a.need.agrees c d) :
    Executes d r h pool qs out t ↔ a.need.fits d := by
  refine ⟨fun e => ?_,fun ok => transfer got run ok same⟩
  obtain ⟨b,hb,yes,_⟩ := of_execution e
  rw [got,Option.some.injEq] at hb
  rwa [hb]

/-- Exactly the computed dictionary suffix always suffices.
    Every shorter seed fails, independent of its contents. -/
theorem minimal_seed (got : probe h.length r pool.length qs = some a)
    (run : Executes c r h pool qs out t) (n : Nat) :
    Executes { c with dictionary := retain n c.dictionary } r h pool qs out t ↔
      a.need.seed ≤ n := by
  obtain ⟨b,e,⟨le,ok⟩,_⟩ := of_execution run
  rw [got,Option.some.injEq] at e
  subst b
  constructor
  · intro run'
    obtain ⟨b,e,⟨le',_⟩,_⟩ := of_execution run'
    rw [got,Option.some.injEq] at e
    subst b
    simp only [retain_length] at le'
    omega
  · intro enough
    refine transfer got run ⟨?_,ok⟩ ?_
    · simp only [retain_length]; omega
    · exact (Context.shrink enough _).symm

end Footprint
end RCompress.Zstd
