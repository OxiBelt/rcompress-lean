import RCompress.Formats.Zstd.Huffman.Alternating.PriceScan

namespace RCompress.Zstd.Huffman.Alternating
open Wire FSE

def fit : Nat → Distribution → Bool
  | n,[] => n == 0
  | n,p::ps => decide (0 < n ∧ -1 ≤ p ∧ p.natAbs ≤ n) && fit (n-p.natAbs) ps

theorem fit_iff (n : Nat) (ps : Distribution) : fit n ps ↔ Fits n ps := by
  induction ps generalizing n with
  | nil => simp [fit,Fits]
  | cons p ps ih => simp [fit,Fits,ih,and_assoc]

def Eligible (d : Description) (ws : List Nat) :=
  d.Valid 6 12 ∧ 2 ≤ ws.length ∧ ws.length ≤ 255 ∧
    ∀ x ∈ ws, 0 < massAt d.weights x

instance (d : Description) (ws : List Nat) : Decidable (Eligible d ws) :=
  decidable_of_iff
    ((5 ≤ d.log ∧ d.log < 21 ∧ d.log ≤ 6 ∧ d.weights.length ≤ 12 ∧
      multiple d.weights ∧ fit (2^d.log) d.weights) ∧
      2 ≤ ws.length ∧ ws.length ≤ 255 ∧ ws.all (fun x => decide (0 < massAt d.weights x))) (by
    simp only [Eligible,Description.Valid,fit_iff,List.all_eq_true,decide_eq_true_eq])

variable {d : Description} {raw : Bytes} {ws : List Nat}

theorem eligible (h : Form d ws raw) : Eligible d ws := by
  obtain ⟨_,_,head,body,_⟩ := h
  obtain ⟨limit,_,_,_,_,_,_,_,steps,_⟩ := body
  have ok := head.valid
  exact ⟨ok,length steps,limit,Sparse.observed (by have := ok.1;omega) ok.2.2.2.2.2 steps⟩

def machine (d : Description) := build d.log d.weights

theorem supported (ok : Eligible d ws) : ∀ x ∈ ws, (machine d).Layout x :=
  fun x hx => description_layout ok.1.emits (ok.2.2.2 x hx)

theorem hasData (ok : Eligible d ws) : ∃ raw, writeDuo (machine d) ws = some raw := by
  obtain ⟨⟨i,j,c⟩,eq⟩ := dual_exists ok.2.1 (supported ok) (build_size ..)
  simp [writeDuo,eq]

def quote (d : Description) (ws : List Nat) : Option Nat :=
  if Eligible d ws then do
    let s ← payloadPrice (machine d) d.weights.length ws
    let n := d.bytes.length+s
    if n < 128 then some (1+n) else none
  else none

def render (d : Description) (ws : List Nat) :=
  if Eligible d ws then compressedWeights d ws else none

end RCompress.Zstd.Huffman.Alternating
