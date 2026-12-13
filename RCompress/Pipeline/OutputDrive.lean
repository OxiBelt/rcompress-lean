import RCompress.Pipeline.OutputProof
import RCompress.Pipeline.BundleDrain

namespace RCompress.Brotli.Rolling.Quota
open Wire LZ

variable {k q : Nat} {c : Cursor} {o : Offer} {out : Buffer} {s : Resume.Stage}

def pull (k q : Nat) (c : Cursor) := drive k q c.state c.suffix c.live

theorem descent (found : pull k q c = .output o) :
    short (measure k o.resume.state o.resume.suffix) (measure k c.state c.suffix) ∧
      q ≤ o.data.size := by
  obtain ⟨sent,s,ok⟩ := c.live
  have h := drive_ok k q ok c.suffix c.live
  rw [← pull,found] at h
  exact ⟨h.2.1,h.1⟩

/-- Executable materializer. A streaming caller can instead write
    each bounded piece to its own sink and then ask for the next cursor. -/
def collect (k q : Nat) (c : Cursor) (out : Buffer) : Delivery :=
  match _hit : pull k q c with
  | .wait ready => ⟨out,ready⟩
  | .output job => collect k q job.resume (job.data.send q 0 out)
termination_by measure k c.state c.suffix
decreasing_by exact (descent _hit).1

theorem collect_ok (k : Nat) (pq : 0 < q) (c : Cursor) (out : Buffer) {s : Resume.Stage}
    (ok : Rel out.toList c.state s) :
    let done := collect k q c out
    Tracks done.sent.toList done.cursor (Resume.pump k s c.suffix) := by
  have h := drive_ok k q ok c.suffix c.live
  rw [← pull] at h
  rw [collect]
  split
  next stay =>
    rw [stay] at h;exact h
  next o got =>
    rw [got] at h
    obtain ⟨_,_,t,next,equal⟩ := h
    rw [← equal]
    apply collect_ok k pq _ _ (s := t)
    rw [Bundle.sent _ pq,List.drop_zero]
    exact next
termination_by measure k c.state c.suffix
decreasing_by apply (descent (q := q) _).1;assumption

def post (c : Cursor) (xs : Bytes) : Cursor := {c with suffix := c.suffix++unpack xs}

theorem transfer {f : Resume.Cursor} (k : Nat) (pq : 0 < q) (c : Cursor) (out : Buffer)
    (ok : Tracks out.toList c f) (xs : Bytes) :
    let done := collect k q (post c xs) out
    Tracks done.sent.toList done.cursor (f.feed k xs) := by
  rw [Resume.Cursor.feed,← ok.2]
  exact collect_ok k pq (post c xs) out ok.1

end RCompress.Brotli.Rolling.Quota
