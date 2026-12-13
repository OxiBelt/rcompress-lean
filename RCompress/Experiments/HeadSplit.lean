import RCompress.Experiments.HeadWitness
import RCompress.Cost.PeakDelay

namespace RCompress.Brotli.Limit.Peak.Offset
open Wire

def stalled (large : Bool) := (headerBits (widest large)).take (ceiling large - 1)
def lead (large : Bool) := base large ++ stalled large
def resumeAt (large : Bool) :=
  (headerBits (widest large)).drop (ceiling large-1) ++ encoded (widest large)

theorem size (large : Bool) :
    (stalled large).length+1 = ceiling large ∧ (coding large).Extendible (stalled large) := by
  have length : (headerBits (widest large)).length = ceiling large := headerSize _
  have pos : 0 < ceiling large := by cases large <;> simp [values.1,values.2]
  exact ⟨by rw [stalled,List.length_take,length];omega,
    Grammar.delayed (largest large).1 _ (by omega)⟩

theorem whole (large : Bool) :
    (lead large).length = if large then 2905264 else 2219168 := by
  have len := (size large).1
  rw [lead,List.length_append,offset]
  cases large
  · rw [values.1] at len
    simp only [Bool.false_eq_true,↓reduceIte];omega
  · rw [values.2] at len
    simp only [↓reduceIte];omega

theorem split (large : Bool) :
    unpack (pack (lead large)) = base large ++ stalled large ∧
    pack (lead large) ++ pack (resumeAt large) = framed large := by
  have aligned : (lead large).length % 8 = 0 := by rw [whole];cases large <;> decide
  have eq := (unpack_pack (lead large)).trans (align_already aligned)
  refine ⟨eq,?_⟩
  rw [← pack_append,eq,lead,base,stalled,resumeAt,framed,payload]
  change pack _ = pack ((startWindow large).wire ++
    (first large ++ (Uniform.finalHeader 50640 ++ (headerBits (widest large) ++ encoded (widest large)))))
  simp only [List.append_assoc]
  rw [← List.append_assoc (List.take _ _),List.take_append_drop]

end RCompress.Brotli.Limit.Peak.Offset
