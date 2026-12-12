import RCompress.Formats.Brotli.Resume.Release

namespace RCompress.Brotli.Resume
open Wire

variable {s t : Stage} {pos n : Nat} {bs : Bits} {xs : Bytes}

theorem Trace.retains (path : Trace pos s t bs) : s.buffer.toList <+: t.buffer.toList := by
  induction path with
  | nil => exact List.prefix_rfl
  | next step _ ih => exact step.retains.trans ih

theorem Early.extend (h : Early pos n s bs xs) (extra : Bits) :
    Early pos n s (bs ++ extra) xs := by
  cases h with
  | raw cap ok =>
    rw [List.append_assoc]
    exact .raw cap ok
  | inserted cmd a b lit =>
    rw [List.append_assoc,List.append_assoc]
    exact .inserted cmd a b lit

namespace Cursor

variable {c : Cursor} {out : Bytes}

theorem committed (c : Cursor) (prefixOk : out <+: c.stage.buffer.toList) :
    c.Offered out.length out :=
  .inl ⟨by simpa [Stage.size] using prefixOk.length_le,List.prefix_iff_eq_take.mp prefixOk⟩

theorem Offered.extends (offer : c.Offered n out) (budget : Nat) (more : Bytes) :
    (c.feed budget more).Offered n out := by
  let next := c.feed budget more
  have alignment : (c.phase+(c.suffix ++ unpack more).length)%8 = 0 := by
    rw [List.length_append,unpack_length]
    have := c.aligned
    omega
  have trace : ∃ a, Trace c.phase c.stage next.stage a ∧ c.suffix ++ unpack more = a ++ next.suffix :=
    pump_path _ _ _ _ alignment
  obtain ⟨front,path,left⟩ := trace
  have len := offer.size.1
  rcases offer with ⟨le,rfl⟩ | ⟨lt,extra,h,rfl⟩
  · have valid := committed next ((List.take_prefix n _).trans path.retains)
    rw [len] at valid
    exact valid
  · have lift {pos : Nat} {s t : Stage} {bs rest front : Bits}
        (head : Early pos (n-s.produced) s bs extra)
        (p : Trace pos s t front) (early : s.produced < n)
        (join : bs ++ unpack more = front ++ rest)
        (same : (s.buffer.toList ++ extra).length = n)
        (phase : padding pos = padding (8-bs.length%8)) :
        (Cursor.mk t rest).Offered n (s.buffer.toList ++ extra) := by
      cases p with
      | nil =>
        rw [List.nil_append] at join
        subst rest
        have congr : padding pos = padding (8-(bs ++ unpack more).length%8) := by
          rw [phase,List.length_append,unpack_length]
          unfold padding
          omega
        exact .inr ⟨early,_,(head.extend _).shift congr,rfl⟩
      | next step trace =>
        rw [List.append_assoc] at join
        have initial := head.next (by omega) step join
        rw [← same]
        exact committed _ (initial.trans trace.retains)
    exact lift h path lt left len rfl

theorem available_mono (h : c.available n = true) (k : Nat) (more : Bytes) :
    (c.feed k more).available n = true := by
  obtain ⟨_,offer⟩ := available_iff.mp h
  exact available_iff.mpr ⟨_,offer.extends k more⟩

end Cursor
end RCompress.Brotli.Resume
