import RCompress.Experiments.TradeWord

namespace RCompress.Shared.Sharp
open Wire Brotli Resize Retention

def fill (p left : Nat) (tail : Bits) : Bits :=
  if left = 0 then tail else
    let raw := rawBlock p (List.replicate (min left 65536) 65)
    raw ++ fill (p+raw.length) (left-65536) tail
termination_by left
decreasing_by omega

def wire (b : Bool) (n : Nat) :=
  pack ((start b).wire ++ fill (start b).wire.length (size n) (terminal b n))

variable {n left : Nat} {b : Bool}

/-- Complete an arbitrary raw fill before one static access.
    The start may be late enough to saturate a smaller window. -/
theorem through {e : Environment} {d : Nat} (n : Nat) (old : e.window ≤ n)
    (sumD : e.window+e.sources.lz.size+1 = d)
    (access : ∀ ctx, e.sources.order ctx = some [table])
    (valid : (params e.large).allowed (One.tag d))
    (h : History) (p : Nat) (sum : h.bytes.size+left = n) :
    ∃ out mark, Tracked e p h out (fill p left (commandEnd e.large d)) [⟨n,d⟩] mark ∧
      out.bytes.size = n+4 := by
  induction left using Nat.strongRecOn generalizing h p with
  | ind left ih =>
    rw [fill]
    split
    next done =>
      subst left
      have pos : h.bytes.size = n := sum
      have bound : h.available e.window = e.window := by
        rw [History.available,pos,Nat.min_eq_left old]
      have hit := term (h := h) (by rw [bound,sumD]) access valid p
      rw [pos] at hit
      refine ⟨_,_,hit,?_⟩
      simp [History.put,text];exact sum
    next more =>
      let raw := List.replicate (min left 65536) (65 : UInt8)
      have len : raw.length = min left 65536 := List.length_replicate
      have first := smallRaw_read (by omega : 0 < raw.length) (by omega)
      have bytes : (alignedLiteral (p+(smallRaw raw.length).length) raw.length).accepts raw
          (List.replicate (padding (p+20)) false ++ Wire.unpack raw) :=
        ⟨rfl,by rw [raw_length]⟩
      have head : Piece e p h false (h.put raw) (rawBlock p raw) [] (some 20) := by
        have spec : Piece e p h false (h.put raw) (rawBlock p raw) []
            (some (smallRaw raw.length).length) := .block first (.literals bytes)
        rw [raw_length] at spec
        exact spec
      have small : (h.put raw).bytes.size + (left-65536) = n := by
        simp only [History.put,Array.size_append,List.size_toArray,len];omega
      obtain ⟨out,mark,tail,amount⟩ :=
        ih (left-65536) (by omega) (h.put raw) (p+(rawBlock p raw).length) small
      exact ⟨out,_,.more head tail,amount⟩

theorem complete (s : Standard) (lo : 10 ≤ n) (hi : n ≤ limit b)
    (h : History) (p : Nat) (sum : h.bytes.size+left = size n) :
    ∃ out mark, Tracked (env s b n) p h out (fill p left (terminal b n)) [point n] mark ∧
      out.bytes.size = size n+4 := by
  have le : size 10 ≤ size n := (Retention.compare lo).mpr lo
  have eq : (env s b n).window+(env s b n).sources.lz.size+1 = distance n := by
    change size 10 + ((file n).compile s).lz.size + 1 = size n+1
    rw [seed,Nat.add_sub_of_le le]
  exact through (size n) le eq (includes s n) (allowed lo hi) h p sum

theorem witness (s : Standard) (lo : 10 ≤ n) (hi : n ≤ limit b) :
    ∃ q, Selection.plan s b (size n+4) (file n).put (wire b n) = some q ∧
      q.menu = choices [point n] 10 (size n-size 10) (limit b) := by
  obtain ⟨out,mark,run,amount⟩ :=
    complete s lo hi {} (start b).wire.length (left := size n) (by simp)
  have field : (start b).Valid true := by cases b <;> simp [start,Window.Valid]
  let p : Report := ⟨start b,summary (size 10) ((file n).compile s).lz.size [point n],
    FirstPad.split mark (fill (start b).wire.length (size n) (terminal b n))⟩
  refine ⟨⟨file n,p,out.bytes.toList⟩,Selection.plan_iff.mpr
    ⟨File.read_iff.mp (File.roundtrip (legal hi)),?_,field,_,_,_,_,run,rfl,rfl,rfl,rfl⟩,?_⟩
  · simp [amount]
  · simp only [Selection.Catalog.menu,p,start,choices,accumulate_eq,seed,
      show (file n).lz.length = size n-size 10 by simp [file]]
    rfl

end RCompress.Shared.Sharp
