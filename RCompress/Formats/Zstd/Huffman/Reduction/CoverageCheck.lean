import RCompress.Formats.Zstd.Huffman.Reduction.TableLowerBound

namespace RCompress.Zstd.Huffman.Reduction
open Wire FSE Alternating

def hit (xs : Array (Option Nat)) (j : Band) :=
  match xs[(stop j).val]?.getD none with
  | none => false
  | some m => decide (m ≤ expected j)

def bucket (p : Method) (keys : List Band) :=
  let fees := (row p).toArray
  keys.filter (hit fees)

def splitOK (p : Method) (keys : List Band) :=
  let xs := bucket p keys
  xs.all (fun i => xs.all (fun j => i == j))

theorem hit_iff (p : Method) (j : Band) : hit (row p).toArray j ↔ Reaches p j := by
  unfold hit
  rw [List.getElem?_toArray,atOrigin,Option.getD_some]
  constructor
  · intro yes
    split at yes
    · contradiction
    next m h =>
      rw [Method.same] at h
      obtain ⟨out,wire,eq⟩ := Option.map_eq_some_iff.mp h
      exact ⟨out,Method.produces wire,by rw [eq];exact of_decide_eq_true yes⟩
  · rintro ⟨bytes,rel,lim⟩
    obtain ⟨m,price,low⟩ := Method.best rel
    rw [price]
    exact decide_eq_true (Nat.le_trans low lim)

theorem member_iff {p : Method} {keys : List Band} {j : Band} :
    j ∈ bucket p keys ↔ j ∈ keys ∧ Reaches p j := by
  simp only [bucket,List.mem_filter,hit_iff]

theorem check_iff (keys : List Band) :
    reduced.all (fun p => splitOK p keys) ↔ separated keys := by
  simp only [List.all_eq_true,splitOK,member_iff,beq_iff_eq]
  constructor
  · intro check p m i a j b l r
    exact check p m i ⟨a,l⟩ j ⟨b,r⟩
  · rintro apart p m i ⟨a,l⟩ j ⟨b,r⟩
    exact apart p m i a j b l r

end RCompress.Zstd.Huffman.Reduction
