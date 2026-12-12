import RCompress.Formats.Brotli.Resume.Offer

namespace RCompress.Brotli.Resume
open Wire

variable {s t : Stage} {pos need k : Nat} {bs a rest later : Bits} {xs : Bytes}

theorem Early.next (early : Early pos need s bs xs) (posNeed : 0 < need)
    (step : Step pos s t a) (same : bs ++ later = a ++ rest) :
    s.buffer.toList ++ xs <+: t.buffer.toList := by
  cases early with
  | @raw e h last n xs bits r le read =>
    cases step with
    | @raw _ _ _ _ full _ raw =>
      obtain ⟨small,split⟩ := raw_take le raw
      rw [List.append_assoc,split,List.append_assoc] at same
      obtain ⟨eq,_⟩ := Grammar.unique _ read small same
      rw [after_buffer,History.put_list,eq]
      exact keep_left _ (List.take_prefix ..)
  | @inserted e h last c cats k q kind ins head body tail cmd le bound lit =>
    cases step with
    | close => omega
    | issue _ plan _ action _ =>
      have cHit := Grammar.run_append _ cmd (body ++ (tail ++ later))
      have lHit := Grammar.run_append _ lit (tail ++ later)
      have pHit := Grammar.run_append _ plan rest
      rw [← same,List.append_assoc,List.append_assoc] at pHit
      have agreed := plan_prefix (e := e) (h := h) le cHit lHit pHit
      exact (keep_left _ agreed).trans (insertion action)

theorem Early.stable {h : History} (early : Early pos need s bs xs) (posNeed : 0 < need)
    (run : Run pos s h a) (same : bs ++ later = a ++ rest) :
    s.buffer.toList ++ xs <+: h.bytes.toList := by
  cases run with
  | stop => cases early
  | next step tail =>
    rw [List.append_assoc] at same
    exact (early.next posNeed step same).trans tail.retains

namespace Cursor

def phase (c : Cursor) := 8-c.suffix.length%8

def available (c : Cursor) (n : Nat) : Bool :=
  if n ≤ c.stage.produced then true
  else (peek c.phase (n-c.stage.produced) c.stage c.suffix).isSome

def Offered (c : Cursor) (n : Nat) (out : Bytes) :=
  (n ≤ c.stage.produced ∧ out = c.stage.buffer.toList.take n) ∨
  (c.stage.produced < n ∧ ∃ more,
    Early c.phase (n-c.stage.produced) c.stage c.suffix more ∧
    out = c.stage.buffer.toList ++ more)

variable {c : Cursor} {n : Nat} {out : Bytes}

theorem available_iff : c.available n = true ↔ ∃ out, c.Offered n out := by
  rw [available]
  by_cases le : n ≤ c.stage.produced
  · exact ⟨fun _ => ⟨_,.inl ⟨le,rfl⟩⟩,fun _ => ite_eq_left le⟩
  · rw [ite_eq_right le,Option.isSome_iff_exists]
    constructor
    · rintro ⟨_,hit⟩
      exact ⟨_,.inr ⟨Nat.lt_of_not_ge le,_,peek_iff.mp hit,rfl⟩⟩
    · rintro ⟨_,⟨small,_⟩ | ⟨_,_,early,_⟩⟩
      · contradiction
      · exact ⟨_,peek_iff.mpr early⟩

theorem Offered.size (offer : c.Offered n out) : out.length = n ∧ n ≤ c.stage.demand := by
  rcases offer with ⟨le,rfl⟩ | ⟨more,u,early,rfl⟩
  · have := c.stage.le
    rw [List.length_take,Array.length_toList,c.stage.size]
    omega
  · have := early.limited
    rw [List.length_append,Array.length_toList,c.stage.size,early.size]
    omega

theorem Offered.agrees (offer : c.Offered n out) (safe : c.stage.demand ≤ k)
    {input finalBytes : Bytes} (ok : (c.feed k input).finish = some finalBytes) :
    out = finalBytes.take n := by
  obtain ⟨h,r,done,_,rfl⟩ := end_iff.mp ok
  have aligned : (c.phase+(c.suffix ++ unpack input).length)%8 = 0 := by
    rw [phase,List.length_append,unpack_length]
    omega
  obtain ⟨_,bits,run,eq⟩ := (finished_iff safe aligned).mp done
  have same : out <+: h.bytes.toList := by
    rcases offer with ⟨le,rfl⟩ | ⟨lt,_,early,rfl⟩
    · exact (List.take_prefix ..).trans run.retains
    · exact early.stable (by omega) run eq
  have e := List.prefix_iff_eq_take.mp same
  rwa [offer.size.1] at e

theorem available_bound (offer : c.available n = true) (safe : c.stage.demand ≤ k)
    {input finalBytes : Bytes} (ok : (c.feed k input).finish = some finalBytes) :
    n ≤ finalBytes.length := by
  obtain ⟨out,h⟩ := available_iff.mp offer
  have eq := congrArg List.length (h.agrees safe ok)
  rw [h.size.1,List.length_take] at eq
  omega

end Cursor
end RCompress.Brotli.Resume
