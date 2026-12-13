import RCompress.Experiments.PeakReads

namespace RCompress.Brotli.Limit.Peak
open Wire

def advance (h : History) : History :=
  ⟨(h.put [0,0,0]).bytes,h.recent.record 16 1⟩

theorem advanceCount (h : History) : (advance h).bytes.size = h.bytes.size+3 := by
  simp [advance,History.put]

theorem copied (h : History) (e : Environment) (valid : 0 < e.window) :
    Applies e h ⟨[0],some (action e (h.prior 1)),{}⟩ (advance h) := by
  have size : 1 ≤ (h.put [0]).bytes.toList.length := by simp [History.put]
  have pair : LZ.Copy (h.put [0]).bytes.toList 1 [0,0] := by
    have eq : LZ.scalar (h.put [0]).bytes.toList 1 2 = [0,0] := by
      rw [History.put_list,LZ.scalar,LZ.scalar,LZ.scalar];simp
    rw [← eq];exact LZ.scalar_spec (by decide) size
  have le : 1 ≤ (h.put [0]).available e.window := by simp [History.available,History.put];omega
  have endAt : (advance h).bytes.toList = (h.put [0]).bytes.toList ++ [0,0] := by
    simp [History.put,advance]
  exact .localCopy le pair rfl endAt

def bodyBits (flag : Design) (xs : List Bits) := xs.flatMap (unitBits flag)

theorem body_ok {a z : Category} {xs : List Bits} (path : Visits a xs z) (endAll : z.covered)
    (flag : Design) (e : Environment) (valid : 0 < e.window) (h : History) :
    ∃ final, Body e (tables flag) (categories a) h (3*xs.length) final (bodyBits flag xs) ∧
      final.bytes.toList = h.bytes.toList ++ List.replicate (3*xs.length) 0 := by
  induction path generalizing h with
  | nil =>
    refine ⟨h,.endBlock ?_,by simp⟩
    simp [Categories.covered,categories,endAll]
  | @cons a b _ u xs first _ ih =>
    obtain ⟨result,body,eq⟩ := ih endAll (advance h)
    have size := advanceCount h
    have step := unit flag e h first (n := 3*(xs.length+1)) (by omega)
    have rest : 3*(xs.length+1) - ((advance h).bytes.size-h.bytes.size) = 3*xs.length := by omega
    refine ⟨result,.command (by simp) step (by change 0 < 2;decide) (copied h e valid)
      (by rw [List.length_cons];omega) (by rwa [List.length_cons,rest]),?_⟩
    rw [eq,advance,History.put_list,List.length_cons,show 3*(xs.length+1) = 3+3*xs.length by omega,
      ← List.replicate_append_replicate,List.append_assoc]
    rfl

def encoded (flag : Design) :=
  copiesOf 16625 (unitBits flag []) ++ copiesOf 255 (unitBits flag switchBits)

theorem body_eq (flag : Design) : bodyBits flag schedule = encoded flag := by
  simp only [bodyBits,schedule,encoded,List.flatMap_def,List.map_replicate,copiesOf,
    List.map_append,List.flatten_append]

theorem bodySize (flag : Design) : (encoded flag).length = 53700 := by
  have cmdLen : (cmdCode.word 136).length = 1 :=
    pair_size (by decide : 136+1 < 704)
  have litLen : (litCode.word 0).length = 1 := pair_size (by decide : 0+1 < 256)
  have distLen : ((distanceCode flag).word 16).length = 1 := pair_size (extent flag).2.2
  have typeLen : (typeCode.word 1).length = 1 := pair_size (by decide : 1+1 < 258)
  have countLen : (countCode.word 0).length = 1 :=
    (word_length completeCounts 0).trans rfl
  simp only [encoded,List.length_append,repeated,unitBits,litBits,distBits,tagBits,
    switchBits,cmdLen,litLen,distLen,typeLen,countLen,low_length,List.length_nil]

end RCompress.Brotli.Limit.Peak
