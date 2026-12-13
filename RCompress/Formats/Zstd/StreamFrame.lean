import RCompress.Formats.Zstd.StreamBody

namespace RCompress.Zstd.Incremental
open Wire LZ SplitReplay

variable {p : Policy} {xs out : Bytes} {k : Nat} {seen : Bool}

def enter (p : Policy) (h : Header) (d : Dictionary) :=
  running h (source p h d) d.tracks (Ring.create 0) []

theorem begin_iff {h : Header} {q : State × Bytes} :
    begin p k (some h) = some q ↔
      h.window ≤ p.maxWindow ∧ ∃ d, chooseDictionary p h.dictionary = some d ∧
        q = (⟨k,.payload (enter p h d)⟩,[]) := by
  simp only [begin,enter,running,digest,XXH.feed,List.foldl_nil,List.length_nil]
  split
  next admitted =>
    simp only [admitted,true_and,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.some.injEq,ite_self]
    grind
  next => simp [*]

theorem first (nonempty : xs ≠ []) :
    consume p k (.frames seen) xs = some out ↔
    ∃ f pre tail a z, FrameSpec f pre ∧ FrameOutput p f a ∧
      xs = pre++tail ∧ a.length ≤ k ∧
      consume p (k-a.length) (.frames true) tail = some z ∧ out = a++z := by
  rw [event (.inr nonempty)]
  simp only [scanner,Scanner.left_eq,Scanner.filter_iff]
  constructor
  · rintro ⟨s,data,r,ys,⟨openingValue,head,accepted⟩,next,rfl⟩
    cases openingValue with
    | none =>
      obtain ⟨_,_,pre,frame,eq⟩ := discard.mp head
      cases accepted
      exact ⟨_,pre,r,[],ys,frame,.skip ..,eq,Nat.zero_le _,next,rfl⟩
    | some h =>
      obtain ⟨header,tag,input⟩ := header_iff.mp (standard.mp head)
      obtain ⟨window,d,dict,eq⟩ := begin_iff.mp accepted
      cases eq
      have start : (Ring.create 0).Growing (source p h d).ceiling [] := Ring.blank _
      change consume p k (.payload (enter p h d)) r = _ at next
      unfold enter at next
      obtain ⟨bs,raw,rest,output,last,z,spec,run,len,more,check,made⟩ := (body start).mp next
      rw [List.nil_append] at check
      obtain ⟨size,cs,tr,tail,wire,good,final,done⟩ := close_iff.mp check
      rw [context_eq] at run
      exact ⟨_,_,tail,output,z,.standard tag spec wire,.standard window dict run size good,
        by rw [input,more,final];simp,len,done,made⟩
  · rintro ⟨f,pre,tail,a,z,frame,result,rfl,limit,done,rfl⟩
    cases f with
    | skip tag payload =>
      cases result
      exact ⟨⟨k,.frames true⟩,[],tail,z,⟨none,discard.mpr ⟨tag,payload,pre,frame,rfl⟩,rfl⟩,
        done,rfl⟩
    | standard h bs cs =>
      cases frame with
      | @standard _ _ _ header data tr tag blocks trailer =>
        cases result with
        | @standard _ _ _ d output last window dict run size good =>
          refine ⟨⟨k,.payload (enter p h d)⟩,[],data++tr++tail,a++z,
            ⟨some h,standard.mpr (header_iff.mpr ⟨_,tag,by simp⟩),
              begin_iff.mpr ⟨window,d,dict,rfl⟩⟩,?_,rfl⟩
          change consume p k (.payload (enter p h d)) _ = _
          unfold enter
          rw [body (Ring.blank _)]
          rw [← context_eq] at run
          exact ⟨bs,data,tr++tail,a,_,z,blocks,run,limit,List.append_assoc ..,
            close_iff.mpr ⟨size,cs,tr,tail,trailer,good,rfl,done⟩,rfl⟩

end RCompress.Zstd.Incremental
