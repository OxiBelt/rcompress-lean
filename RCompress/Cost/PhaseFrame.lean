import RCompress.Algorithms.PrunedChoice

namespace RCompress.Zstd.Literals

def Equivalent (x y : Scheme) := ∀ old xs, xs.length ≤ 131072 →
  (x.select old xs).data.length = (y.select old xs).data.length ∧
    (x.select old xs).next = (y.select old xs).next

theorem ties (b : Huffman.Book) (xs a c : Bytes) (base : Offer) (sz : a.length = c.length) :
    let first := (Proposal.mk b (some a)).improve xs base
    let other := (Proposal.mk b (some c)).improve xs base
    first.size = other.size ∧ first.next = other.next := by
  simp only [Proposal.improve,Proposal.score,Proposal.tree,Option.getD_some,sz]
  split
  · split <;> exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩

end RCompress.Zstd.Literals

namespace RCompress.Zstd.FSE.Sparse.Frontier
open Huffman Literals

theorem equivalent : Equivalent scheme (Sparse.scheme true) := by
  intro old xs cap
  rw [(scheme.valid old xs cap).2.1,((Sparse.scheme true).valid old xs cap).2.1]
  simp only [scheme,Sparse.scheme]
  by_cases many : Training.varied xs
  · rw [install_eq _ _ many,Sparse.install_eq _ _ _ many]
    exact ties _ _ _ _ _ (result (Training.complete many)).2.1
  · simp [install,Sparse.install,many]

end RCompress.Zstd.FSE.Sparse.Frontier

namespace RCompress.Zstd.Group
variable {x y : Literals.Scheme}

theorem sameProposal (eq : Literals.Equivalent x y) (source : Source)
    (state : Tracks) (xs : Bytes) (cap : xs.length ≤ 131072) :
    let a := (withTrees x source).propose state xs
    let b := (withTrees y source).propose state xs
    a.payload.length = b.payload.length ∧ a.next = b.next := by
  have enough : (pool (source.tokens xs)).length ≤ 131072 := by
    have := (charges source cap).2.1
    unfold literals at this;omega
  have same := eq state.tree _ enough
  simp only [withTrees,treeOffer,List.length_append,same.1,same.2]
  exact ⟨True.intro,True.intro⟩

theorem sameOutput (eq : Literals.Equivalent x y) (source : Source)
    (state : Tracks) (xs : Bytes) (last : Bool) (cap : xs.length ≤ 131072) :
    let a := pick (withTrees x source) state xs last
    let b := pick (withTrees y source) state xs last
    a.1.bytes.length = b.1.bytes.length ∧ a.2 = b.2 := by
  obtain ⟨size,next⟩ := sameProposal eq source state xs cap
  dsimp only
  constructor
  · rw [pick_size,pick_size,size]
  · simp only [pick,choose,size,next]
    split <;> rfl

theorem sameBody (eq : Literals.Equivalent x y) (src : Source) (n b : Nat) (xs : Bytes)
    (state : Tracks) (small : b ≤ 131072) (enough : xs.length ≤ (n+1)*b) :
    (body (plan (withTrees x src) b state xs n)).length =
      (body (plan (withTrees y src) b state xs n)).length := by
  induction n generalizing xs state with
  | zero =>
    simp only [Nat.zero_add,Nat.one_mul] at enough
    simpa [body,plan] using (sameOutput eq src state xs true (by omega)).1
  | succ n ih =>
    rw [Nat.succ_mul] at enough
    obtain ⟨size,next⟩ := sameOutput eq src state (xs.take b) false (by rw [List.length_take];omega)
    have later := ih (xs.drop b) (pick (withTrees y src) state (xs.take b) false).2
      (by rw [List.length_drop];omega)
    simp only [plan,body,List.flatMap_cons,List.length_append,size,next]
    exact congrArg (_+·) later

theorem sameFrame (eq : Literals.Equivalent x y) (src : Source) (n : Nat) (xs : Bytes) :
    (frame (withTrees x src) n xs).length = (frame (withTrees y src) n xs).length := by
  rw [frame,frame,List.length_append,List.length_append,blocks_eq,blocks_eq,
    sameBody eq src _ (width n) _ _ (Nat.min_le_left ..) (enough xs n)]

end RCompress.Zstd.Group
