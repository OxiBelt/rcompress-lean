import RCompress.Formats.Zstd.Templates.Schedule.BlockRealization

namespace RCompress.Zstd.Templates.Schedule
open Huffman

def pull (left : Nat) : List Mark → State × List Mark
  | [] => (none,[])
  | m::rest => if m.remaining = left then (some m.origin,rest) else (none,m::rest)

/-- Count down once per block, without taking the length of every suffix. -/
def render (s : State) (ms : List Mark) (count : Nat) : List Bytes → List Block
  | [] => []
  | x::xs =>
    let next := pull (count-1) ms
    emit s x xs.isEmpty next.1 :: render (after s next.1) next.2 (count-1) xs

def Fits (chunks : List Bytes) := ∀ x ∈ chunks, x.length ≤ 131072

theorem shape {chunks : List Bytes} (nonempty : chunks ≠ []) (fits : Fits chunks)
    (s : State) (ms : List Mark) (count : Nat) :
    BlockStream 131072 (render s ms count chunks) (Group.body (render s ms count chunks)) := by
  induction chunks generalizing s ms count with
  | nil => contradiction
  | cons x xs ih =>
    have ok := legal (fits x List.mem_cons_self) s (pull (count-1) ms).1 xs.isEmpty
    have fmt := Block.shape_iff.mpr ⟨ok.1,rfl⟩
    cases xs with
    | nil =>
      simp only [render,Group.body,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      exact .last fmt ok.2
    | cons y ys =>
      rw [render,Group.body,List.flatMap_cons]
      exact .more fmt ok.2 (ih (by simp) (fun z m => fits z (List.mem_cons_of_mem _ m)) _ _ _)

theorem countBlocks (s : State) (ms : List Mark) (count : Nat) (chunks : List Bytes) :
    (render s ms count chunks).length = chunks.length := by
  induction chunks generalizing s ms count with
  | nil => rfl
  | cons x xs ih => rw [render,List.length_cons,ih,List.length_cons]

end RCompress.Zstd.Templates.Schedule
