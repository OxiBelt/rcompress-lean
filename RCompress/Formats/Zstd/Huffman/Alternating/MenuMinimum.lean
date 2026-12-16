import RCompress.Formats.Zstd.Huffman.Alternating.RivalPrices

namespace RCompress.Zstd.Huffman.Alternating
open Wire FSE

def bids (methods : List Method) (ws : List Nat) : List (Method × Nat) :=
  methods.filterMap (fun p => (p.price ws).map (p,·))

def select (methods : List Method) (ws : List Nat) :=
  let items := bids methods ws
  if h : items ≠ [] then some (items.minOn Prod.snd h) else none

def emit (methods : List Method) (ws : List Nat) :=
  (select methods ws).bind (fun row => row.1.send ws)

def Rival (methods : List Method) (ws : List Nat) (bytes : Bytes) :=
  ∃ p ∈ methods, p.Rel ws bytes

variable {methods : List Method} {ws : List Nat} {p : Method} {n : Nat} {raw : Bytes}

theorem bid : (p,n) ∈ bids methods ws ↔ p ∈ methods ∧ p.price ws = some n := by
  simp [bids,Option.map_eq_some_iff]

theorem haveBid (h : Rival methods ws raw) :
    ∃ p m, (p,m) ∈ bids methods ws ∧ m ≤ raw.length := by
  obtain ⟨p,mem,yes⟩ := h
  obtain ⟨m,eq,le⟩ := Method.best yes
  exact ⟨p,m,bid.mpr ⟨mem,eq⟩,le⟩

theorem winner (h : select methods ws = some (p,n)) :
    p ∈ methods ∧ p.price ws = some n ∧
    ∀ other, Rival methods ws other → n ≤ other.length := by
  rw [select] at h
  split at h
  next nonempty =>
    have hit := Option.some.inj h
    have mem := bid.mp (show (p,n) ∈ bids methods ws from hit ▸ List.minOn_mem)
    refine ⟨mem.1,mem.2,?_⟩
    intro other r
    obtain ⟨q,k,inList,le⟩ := haveBid r
    have low := List.apply_minOn_le_of_mem (f := Prod.snd) inList
    rw [hit] at low
    exact Nat.le_trans low le
  next => contradiction

theorem successful (h : emit methods ws = some raw) :
    Rival methods ws raw ∧ WeightSpec ws raw ∧
      ∀ other, Rival methods ws other → raw.length ≤ other.length := by
  obtain ⟨⟨q,k⟩,chosen,result⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨inList,price,min⟩ := winner chosen
  change q.send ws = some raw at result
  rw [Method.same,result,Option.map_some,Option.some.injEq] at price
  have justified := Method.produces result
  exact ⟨⟨q,inList,justified⟩,Method.valid justified,price.symm ▸ min⟩

theorem possible (h : Rival methods ws raw) :
    ∃ bytes, emit methods ws = some bytes ∧ bytes.length ≤ raw.length := by
  obtain ⟨p,n,mem,_⟩ := haveBid h
  have live := List.ne_nil_of_mem mem
  let best := (bids methods ws).minOn Prod.snd live
  have chosen : select methods ws = some (best.1,best.2) := by
    simp only [select,dite_eq_left live];rfl
  obtain ⟨_,eq,opt⟩ := winner chosen
  rw [Method.same] at eq
  obtain ⟨bytes,hit,cost⟩ := Option.map_eq_some_iff.mp eq
  exact ⟨bytes,by rw [emit,chosen];exact hit,cost ▸ opt raw h⟩

end RCompress.Zstd.Huffman.Alternating
