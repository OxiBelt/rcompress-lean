import RCompress.Formats.Zstd.ZstdDriver

namespace RCompress.Zstd.Incremental
open Wire LZ SplitReplay

variable {p : Policy} {k : Nat} {xs out : Bytes}

theorem event {m : Mode} (live : (machine p).done ⟨k,m⟩ = false ∨ xs ≠ []) :
    consume p k m xs = some out ↔
      ∃ t a tail z, (scanner p k m).read xs = some ((t,a),tail) ∧
        consume p t.left t.mode tail = some z ∧ out = a++z := by
  cases xs with
  | nil =>
    obtain ⟨u,first⟩ := (machine p).active ⟨k,m⟩
    change (scanner p k m).start = .need u at first
    have done := live.resolve_right (by simp)
    simp only [consume,Driver.nil,done,Bool.false_eq_true,↓reduceIte,Scanner.read,first,
      Scanner.fromState,Scanner.feed,Scanner.finish]
    simp
  | cons b xs => exact Driver.event_iff b

theorem checksum {v : Nat} : consume p k (.check v) xs = some out ↔
    ∃ tag tail, Trailer true (some v) tag ∧ xs = tag++tail ∧
      consume p k (.frames true) tail = some out := by
  rw [event (.inl rfl)]
  simp only [scanner,Scanner.right_eq,Scanner.filter_iff]
  constructor
  · rintro ⟨s,a,r,z,⟨x,field,ok⟩,next,rfl⟩
    rw [verify] at ok
    split at ok
    next accepted =>
      subst x
      cases ok
      obtain ⟨tag,h,eq⟩ := trailer_iff.mp field
      exact ⟨_,_,h,eq,next⟩
    next => contradiction
  · rintro ⟨tag,tail,h,rfl,run⟩
    exact ⟨⟨k,.frames true⟩,[],tail,out,
      ⟨v,trailer_iff.mpr ⟨tag,h,rfl⟩,by simp [verify]⟩,run,rfl⟩

def digest (h : Header) (data : Bytes) :=
  if h.checksum then XXH.feed XXH.start data else XXH.start

theorem joined (h : Header) (a b : Bytes) :
    extend h.checksum (digest h a) b = digest h (a++b) := by
  cases on : h.checksum <;> simp [extend,digest,on,XXH.feed_append]

def closing (p : Policy) (k : Nat) (h : Header) (data xs : Bytes) :=
  (close h data.length (digest h data)).bind fun mode => consume p k mode xs

theorem close_iff {h : Header} {data : Bytes} :
    closing p k h data xs = some out ↔ lengthOK h.content data.length ∧
      ∃ cs tag rest, Trailer h.checksum cs tag ∧ Check data h.checksum cs ∧
        xs = tag++rest ∧ consume p k (.frames true) rest = some out := by
  unfold closing close
  split
  next len =>
    rw [and_iff_right len]
    cases flag : h.checksum with
    | false =>
      simp [Check]
      constructor
      · intro run;exact ⟨none,[],rfl,rfl,xs,rfl,run⟩
      · rintro ⟨_,tag,tr,rfl,r,rfl,done⟩
        have nil : tag = [] := tr
        subst tag;exact done
    | true =>
      simp only [↓reduceIte,Option.bind_some,checksum,digest,flag]
      constructor
      · rintro ⟨tag,rest,tr,eq,run⟩
        exact ⟨_,_,_,tr,.inr ⟨rfl,_,XXH.hash_spec data,rfl⟩,eq,run⟩
      · rintro ⟨cs,tag,rest,tr,hc,eq,run⟩
        rcases hc with ⟨falseEq,_⟩|⟨_,value,hv,rfl⟩
        · contradiction
        have same := XXH.digest_iff.mp hv
        subst value
        exact ⟨_,_,tr,eq,run⟩
  next bad => simp [bad]

end RCompress.Zstd.Incremental
