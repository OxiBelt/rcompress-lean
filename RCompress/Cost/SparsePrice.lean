import RCompress.Formats.Zstd.FSE.SparseLayout
import RCompress.Algorithms.WeightBank

namespace RCompress.Zstd.FSE.Sparse
open Wire PrefixCode Huffman

def wants (ws : List Nat) :=
  (List.range 12).map fun i => Demand.mk ((Dyadic.charged ws).count i) (decide (i ∈ ws))

variable {d i : Nat} {ks ws : List Nat} {j : Nat} {bs : Bits}

@[simp] theorem wants_length (ws : List Nat) : (wants ws).length = 12 := by simp [wants]

theorem wanted (ok : Feasible d (wants ws) ks) (depth : 4 ≤ d)
    (mem : i ∈ ws) (live : i < 12) : Priced d ks i := by
  have found : (wants ws)[i]? = some ⟨(Dyadic.charged ws).count i,true⟩ := by
    rw [wants,List.getElem?_map,List.getElem?_range live];simp [mem]
  exact prices ok depth found rfl

theorem frequency (ws : List Nat) : (wants ws).map Demand.uses = histogram 12 (Dyadic.charged ws) := by
  apply List.ext_getElem
  · simp
  · intro i _ hi
    have lt : i < 12 := by simpa using hi
    have value := PrefixCode.frequency (Dyadic.charged ws) lt
    rw [width,List.getElem?_eq_getElem hi,Option.getD_some] at value
    simp only [wants,List.getElem_map,List.getElem_range,value]

theorem amount (q : List Nat) (live : ∀ i ∈ ws, i < 12) :
    fee d (wants ws) q = Dyadic.cost (widths d q) ws := by
  rw [fee,frequency,histogram_price _ (Dyadic.legal live)]
  rfl

theorem transition {w : Nat} (pos : 0 < w) (cap : w ≤ d) (live : j < 2^(d-w)) :
    ((Split.normalized d (2^(d-w))).span j).width = w := by
  have power : 2^((2^(d-w)).log2+1) = 2^(d-w)*2 := by rw [Nat.log2_two_pow,Nat.pow_succ]
  have wide : (Split.normalized d (2^(d-w))).wide = 2^(d-w) := by
    simp only [Split.normalized,power];omega
  rw [Split.span,ite_eq_left (show j < (Split.normalized d (2^(d-w))).wide from wide.symm ▸ live)]
  simp [Split.normalized];omega

theorem Priced.edge {x y : Nat} (ok : Priced d ks i)
    (step : (machine d ks).Edge x i y bs) : bs.length = width (widths d ks) i := by
  obtain ⟨band,eq,_,code⟩ := step
  obtain ⟨j,a,b⟩ := List.mem_iff_getElem.mp (Table.source_mem eq)
  have hit := List.getElem?_eq_getElem a
  rw [b] at hit
  have found := ok.layout.2.2 j a x hit
  rw [eq] at found
  have same := (Cell.mk.inj (Option.some.inj found)).2
  have cost : bs.length = band.width := by simpa using code.1
  rw [cost,same,Table.split,ok.length]
  rw [ok.length] at a
  exact transition ok.positive ok.limit a

theorem dual_cost (live : ∀ i ∈ ws, Priced d ks i)
    (got : encodeDual (machine d ks) ws = some (i,j,bs)) :
    bs.length = Dyadic.cost (widths d ks) ws := by
  induction ws using encodeDual.induct generalizing i j bs with
  | case1 | case2 => contradiction
  | case3 x y =>
    rw [encodeDual] at got
    rw [Dyadic.finalEmpty got];rfl
  | case4 x y z ws ih =>
    obtain ⟨first,tail⟩ := List.forall_mem_cons.mp live
    rw [encodeDual] at got
    obtain ⟨⟨a,k,more⟩,hit,left⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨⟨u,head⟩,step,eq⟩ := Option.bind_eq_some_iff.mp left
    cases eq
    have len := first.edge (Table.linear_sound step)
    rw [List.length_append,len,ih tail hit]
    simp [Dyadic.cost,Dyadic.charged,bill]

theorem duo (ok : Feasible d (wants ws) ks) (scope : 5 ≤ d ∧ d ≤ 6)
    (live : ∀ i ∈ ws, i < 12) (long : 2 ≤ ws.length) :
    ∃ data, writeDuo (machine d ks) ws = some data ∧
      data.length = (2*d+fee d (wants ws) ks)/8+1 := by
  have all (s) (m : s ∈ ws) := wanted ok (by omega) m (live s m)
  have width : (machine d ks).cells.size = 2^(machine d ks).log := build_size ..
  obtain ⟨⟨a,b,bits⟩,hit⟩ := dual_exists long (fun s m => (all s m).layout) width
  have size := dual_cost all hit
  rw [writeDuo,hit,Option.bind_eq_bind,Option.bind_some]
  refine ⟨_,rfl,?_⟩
  rw [Reverse.finish_size,List.length_append,List.length_append,high_length,high_length,size,
    amount ks live,Nat.two_mul]
  rfl

theorem header (ok : Feasible d (wants ws) ks) :
    (describe d ks).bytes.length = (4+headBits d ks+7)/8 := by
  rw [Description.bytes,pack_length,List.length_append,low_length,headBits,ok.2];rfl

theorem written (ok : Feasible d (wants ws) ks) (scope : 5 ≤ d ∧ d ≤ 6)
    (live : ∀ i ∈ ws, i < 12) (long : 2 ≤ ws.length) (short : ws.length ≤ 255)
    (room : bytes d (wants ws) ks < 128) :
    ∃ data, compressedWeights (describe d ks) ws = some data ∧ WeightSpec ws data ∧
      data.length = 1+bytes d (wants ws) ks := by
  obtain ⟨out,got,sz⟩ := duo ok scope live long
  let raw := little 1 (bytes d (wants ws) ks) ++ ((describe d ks).bytes ++ out)
  have length : ((describe d ks).bytes ++ out).length = bytes d (wants ws) ks := by
    rw [List.length_append,sz,header ok];rfl
  have hit : compressedWeights (describe d ks) ws = some raw := by
    change writeDuo (build (describe d ks).log (describe d ks).weights) ws = _ at got
    simp [compressedWeights,got,length,room,raw,-List.length_append]
  exact ⟨_,hit,compressed_spec (validDesc ok (by simp) scope) short hit,
    by unfold raw;rw [List.length_append,little_length,length]⟩

end RCompress.Zstd.FSE.Sparse
