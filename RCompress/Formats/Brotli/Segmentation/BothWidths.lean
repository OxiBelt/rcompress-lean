import RCompress.Formats.Brotli.Segmentation.BoundaryWitness

namespace RCompress.Brotli.Segment

namespace Joint

abbrev Tag := Nat × Nat

def alphabet : List Tag := [(0,0),(1,1),(2,2),(3,2),(0,2)]

def tag (x : UInt8) : Tag := (request (.shift 0) x,request .ferment x)

def sample (t : Tag) : UInt8 := if t = (0,2) then 248 else leader t.1

theorem actual : ∀ x : UInt8, tag x ∈ alphabet := by decide +kernel

theorem widths {t : Tag} (ok : t ∈ alphabet) : t.1 < 4 ∧ t.2 < 3 := by
  simp only [alphabet,List.mem_cons,List.not_mem_nil,or_false] at ok
  rcases ok with rfl|rfl|rfl|rfl|rfl <;> decide

theorem selected {t : Tag} (ok : t ∈ alphabet) : tag (sample t) = t := by
  simp only [alphabet,List.mem_cons,List.not_mem_nil,or_false] at ok
  rcases ok with rfl|rfl|rfl|rfl|rfl <;> rfl

def Legal (ts : List Tag) := ∀ t ∈ ts, t ∈ alphabet

def join (a b : Nat) := b+27*a

def code (ts : List Tag) :=
  join (table 4 (ts.map Prod.fst)) (table 3 (ts.map Prod.snd))

def paired (xs : Bytes) := code (xs.map tag)

theorem admissible (xs : Bytes) : Legal (xs.map tag) := by
  intro a h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  exact actual _

theorem validTags {ts : List Tag} (ok : Legal ts) :
    Accepts 4 (ts.map Prod.fst) ∧ Accepts 3 (ts.map Prod.snd) := by
  constructor
  · intro x mem
    obtain ⟨t,h,rfl⟩ := List.mem_map.mp mem
    exact (widths (ok t h)).1
  · intro x mem
    obtain ⟨t,h,rfl⟩ := List.mem_map.mp mem
    exact (widths (ok t h)).2

theorem physical {ts : List Tag} (ok : Legal ts) : paired (ts.map sample) = code ts := by
  rw [paired,List.map_map]
  have eq : ts.map (tag ∘ sample) = ts :=
    (List.map_congr_left (g := id) (fun t h => selected (ok t h))).trans (List.map_id _)
  rw [eq]

theorem size {ts : List Tag} (ok : Legal ts) : code ts < 6912 := by
  have a := validTable (validTags ok).1
  have b := validTable (validTags ok).2
  unfold code join;omega

theorem split (xs : Bytes) (p : Nat) :
    paired xs = join (summary (.shift p) xs) (summary .ferment xs) := by
  simp only [paired,code,List.map_map,summary,trace]
  rfl

theorem left (xs : Bytes) (p : Nat) : paired xs / 27 = summary (.shift p) xs := by
  have h : summary .ferment xs < 27 := validTable (valid .ferment xs)
  rw [split xs p,join,Nat.add_mul_div_left _ _ (by decide : 0 < 27),
    Nat.div_eq_of_lt h,Nat.zero_add]

theorem right (xs : Bytes) : paired xs % 27 = summary .ferment xs := by
  have h : summary .ferment xs < 27 := validTable (valid .ferment xs)
  rw [split xs 0,join,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]

end Joint

end RCompress.Brotli.Segment
