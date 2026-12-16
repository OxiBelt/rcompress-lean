import RCompress.Formats.Zstd.Templates.Schedule.RenderSegments

namespace RCompress.Zstd.Templates.Schedule
open Huffman

abbrev Batches := List (List Bytes)
def Ready (bs : Batches) := ∀ p ∈ bs, p ≠ []

def packet (s : State) (p : List Bytes) (last : Bool) : List Block × State :=
  let marks := decisionAt s (jobs p)
  (segment last s marks p.length p,exitState s marks)

def process (s : State) : Batches → List Block
  | [] => []
  | p::ps =>
    let (blocks,t) := packet s p ps.isEmpty
    blocks ++ process t ps

def bill (s : State) : Batches → Nat
  | [] => 0
  | p::ps => value s (jobs p)+bill (endAt s (jobs p)) ps

theorem lastFlag {bs : Batches} (ok : Ready bs) :
    bs.flatten.isEmpty = bs.isEmpty := by
  cases bs with
  | nil => rfl
  | cons p ps =>
    have full := ok p List.mem_cons_self
    cases p with
    | nil => contradiction
    | cons => rfl

theorem packets {bs : Batches} (ok : Ready bs) (s : State) :
    ∃ ms, Route s (jobs bs.flatten) ms (bill s bs) ∧
      process s bs = render s ms bs.flatten.length bs.flatten := by
  induction bs generalizing s with
  | nil => exact ⟨[],.nil _,rfl⟩
  | cons p ps ih =>
    have ready : Ready ps := fun q hit => ok q (List.mem_cons_of_mem _ hit)
    obtain ⟨rest,right,eq⟩ := ih ready (endAt s (jobs p))
    have left := (optimalAt s (jobs p)).1
    have joined := link left right
    have shape : jobs (p++ps.flatten) = jobs p ++ jobs ps.flatten := List.map_append
    rw [show (jobs ps.flatten).length = ps.flatten.length from List.length_map _] at joined
    refine ⟨_,by rw [List.flatten_cons,shape];exact joined,?_⟩
    rw [List.flatten_cons,stitch left right,lastFlag ready]
    unfold endAt at eq
    rw [process,packet,← eq]

end RCompress.Zstd.Templates.Schedule
