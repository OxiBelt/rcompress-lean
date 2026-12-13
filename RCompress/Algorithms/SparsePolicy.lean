import RCompress.Cost.SparseWork
import RCompress.Algorithms.ForwardPolicy
import RCompress.Formats.Zstd.ScheduleSeeds

namespace RCompress.Zstd.FSE.Sparse
open Huffman Literals

def weights (b : Book) := Training.spell b.widths b.depth

theorem canonical {b : Book} {desc : Bytes} (ok : BookSpec b desc) :
    Complete (weights b) b.widths b.depth := by
  obtain ⟨ws,_,valid⟩ := ok
  have eq : weights b = ws := by
    obtain ⟨_,_,_,_,_,last,_,_,limited,_,same⟩ := valid
    rw [weights,Training.spell,same,List.map_append,List.map_cons,List.map_nil,
      List.dropLast_append_of_ne_nil (by simp)]
    simp only [List.dropLast_singleton,List.append_nil,List.map_map]
    have own : ∀ k ∈ ws, (asWidth b.depth ∘ asWidth b.depth) k = id k :=
      fun k h => (Training.invert (limited k (List.mem_append_left _ h))).2
    rw [List.map_congr_left own,List.map_id]
  rw [eq];exact valid

def refit (p : Bool) (s : Schedule.Seed) : Schedule.Seed :=
  let ok := canonical s.spec
  ⟨s.book,send p (weights s.book),⟨_,(sound p ok).1.valid,ok⟩⟩

def install (p : Bool) (old : Option Book) (xs : Bytes) :=
  let base := Forward.carry old xs
  if Training.varied xs then
    let b := Training.book xs
    let ws := weights b
    let chosen := choose p ws
    Forward.install b xs (1+Plan.price ws chosen) (fun _ => some (Plan.write ws chosen)) base
  else base

def replacement (p : Bool) (xs : Bytes) : Proposal :=
  let b := Training.book xs
  ⟨b,some (send p (weights b))⟩

theorem install_eq (p : Bool) (old : Option Book) (xs : Bytes) (many : Training.varied xs) :
    install p old xs = (replacement p xs).improve xs (carry old xs) := by
  rw [install,ite_eq_left many,Forward.carry_eq]
  exact Forward.install_eq _ _ _ _ _ (sound p (Training.complete many)).2.symm

def scheme (p : Bool) : Scheme where
  select := install p
  valid := by
    intro old xs cap
    by_cases many : Training.varied xs
    · rw [install_eq p old xs many]
      have book := Training.complete many
      exact Proposal.improve_ok ⟨_,(sound p book).1.valid,book⟩ (carry_ok cap old) cap
    · simp only [install,many,Forward.carry_eq]
      exact carry_ok cap old

theorem localPrice (p : Bool) (old : Option Book) (xs : Bytes) :
    (install p old xs).size ≤ (adaptive old xs).size + if p then 0 else 1 := by
  by_cases many : Training.varied xs
  · rw [install_eq p old xs many,Proposal.exact _ _ _ (Training.support _),fresh_price old many]
    have bound := comparison p (Training.complete many)
    change min _ (quote (Training.book xs) (send p (Training.spell
      (Training.book xs).widths (Training.book xs).depth)).length xs) ≤ _
    unfold quote Training.emit
    omega
  · simp [install,adaptive,many,Forward.carry_eq]

end RCompress.Zstd.FSE.Sparse
