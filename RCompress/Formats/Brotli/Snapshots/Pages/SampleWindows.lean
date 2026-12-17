import RCompress.Formats.Brotli.Snapshots.Pages.FieldDirectory

namespace RCompress.Brotli.Snapshots.Page
open Wire Wire.Narrow

def entry (a : Narrow.Flat) (i : Nat) := IndexBits.fetch a.directory (24*i) 24

theorem address {ss : List Narrow.Segment} {s : Narrow.Segment} {a : Narrow.Flat} {i : Nat}
    (h : Narrow.flatten ss = some a) (hit : ss[i]? = some s) :
    entry a i = tag (join (ss.take i)).length s.stride ∧
      (join (ss.take i)).length < 65536 := by
  rw [Narrow.flatten] at h
  split at h
  next ok =>
    cases h
    have small : s.stride < 256 :=
      of_decide_eq_true (List.all_eq_true.mp ok.2 _ (List.mem_of_getElem? hit))
    obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp hit
    let front := ss.take i
    let rest := ss.drop (i+1)
    have shape : ss = front ++ ss[i]::rest := by
      unfold front rest
      rw [←List.drop_eq_getElem_cons lt,List.take_append_drop]
    have offset : (join front).length < 65536 := by
      have stop := ok.1
      rw [shape,join,List.flatMap_append,List.length_append] at stop
      unfold join
      omega
    refine ⟨?_,offset⟩
    have inRange : tag (join front).length ss[i].stride < 2^24 := by unfold tag;omega
    have bits : 24*i = 8*(addresses 0 front).length := by
      rw [length_addresses,List.length_take_of_le (Nat.le_of_lt lt)];omega
    simp only [entry]
    conv => lhs;arg 1;arg 1;arg 2;rw [shape]
    rw [Narrow.append,Nat.zero_add,addresses,←List.append_assoc,bits]
    exact Narrow.field (addresses 0 front) _ inRange
  next => contradiction

theorem stride {ss : List Narrow.Segment} {s : Narrow.Segment} {a : Narrow.Flat} {i : Nat}
    (h : Narrow.flatten ss = some a) (hit : ss[i]? = some s) :
    entry a i / 65536 = s.stride := by
  obtain ⟨eq,small⟩ := address h hit
  rw [eq,tag,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt small,Nat.zero_add]

theorem headerSpan (i : Nat) : IndexBits.needed (24*i) 24 = 3 := by
  unfold IndexBits.needed;omega

end RCompress.Brotli.Snapshots.Page
