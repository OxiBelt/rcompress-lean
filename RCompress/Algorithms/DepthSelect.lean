import RCompress.Algorithms.PriceGate

namespace RCompress.Brotli.Write.Train
open PrefixCode

def SearchOK (n : Nat) (xs : List Nat) (rows : List (List Nat)) (x : Entry) :=
  Rated n xs x ∧ ∀ ws ∈ rows, ∀ b, Match n xs ws b → x.total ≤ price b xs

def solve (hist : List Nat) : List (List Nat) → Option Entry
  | [] => none
  | row::rows => do
    let seed ← quote hist row
    return rows.foldl (update hist) seed

def fitBooks (n : Nat) (xs : List Nat) : Option Entry :=
  if Uniform xs then some ⟨Book.singleton n (xs.headD 0),0⟩
  else
    let hist := histogram n xs
    solve hist (bank hist)

variable {n : Nat} {xs ws : List Nat} {rows : List (List Nat)} {b : Book} {x : Entry}

theorem walk (src : Source n xs) (all : ∀ ws ∈ rows, Model n xs ws) (valid : Rated n xs x) :
    let y := rows.foldl (update (histogram n xs)) x
    SearchOK n xs rows y ∧ y.total ≤ x.total := by
  induction rows generalizing x with
  | nil => exact ⟨⟨valid,by simp⟩,Nat.le_refl _⟩
  | cons w rows ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp all
    obtain ⟨ok,low,cheap⟩ := gate src valid head
    obtain ⟨⟨rated,bound⟩,le⟩ := ih tail ok
    refine ⟨⟨rated,?_⟩,Nat.le_trans le low⟩
    intro ws m b r
    rcases List.mem_cons.mp m with rfl|later
    · exact Nat.le_trans le (cheap _ r)
    · exact bound _ later b r

theorem complete (src : Source n xs) (all : ∀ ws ∈ rows, Model n xs ws) (someRow : rows ≠ []) :
    ∃ x, solve (histogram n xs) rows = some x ∧ SearchOK n xs rows x := by
  cases rows with
  | nil => contradiction
  | cons w rows =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp all
    obtain ⟨first,hit,ok,bound⟩ := quotation src head
    obtain ⟨⟨rated,other⟩,le⟩ := walk src tail ok
    rw [solve,hit]
    refine ⟨_,rfl,rated,?_⟩
    intro ws m b r
    rcases List.mem_cons.mp m with rfl|later
    · exact Nat.le_trans le (bound _ r)
    · exact other _ later _ r

theorem assigned (model : Model n xs ws) (issued : assign n ws = some b) : Match n xs ws b := by
  obtain ⟨size,fit,full,live⟩ := model
  obtain ⟨bits,hit,⟨⟨c,read,words⟩,_⟩,_⟩ := Run.FlatCost.optimal (Nat.le_of_eq size) fit full
  rw [assign,hit,Option.map_some] at issued
  cases issued
  exact ⟨_,read,words.has,fun i h => ⟨(words i).1.mpr (live _ h),(words i).2.symm⟩⟩

theorem found (room : n ≤ 32768) (src : Source n xs) :
    ∃ x, fitBooks n xs = some x ∧ Rated n xs x ∧
      (∀ b, build 15 n xs = some b → x.total ≤ price b xs) ∧
      (Uniform xs ≠ true → SearchOK n xs (bank (histogram n xs)) x) := by
  rw [fitBooks]
  split
  next same =>
    obtain ⟨ok,zero⟩ := mono src same
    refine ⟨_,rfl,⟨ok,zero.symm⟩,?_,fun bad => False.elim (bad same)⟩
    intro b built
    rw [build,ite_eq_left same] at built;cases built
    rw [price,zero];exact Nat.le_refl _
  next varied =>
    have legal := fun w h => supported src varied (ws := w) h
    have main := trained_mem room xs
    obtain ⟨x,hit,ok⟩ := complete src legal (List.ne_nil_of_mem main)
    exact ⟨x,hit,ok.1,fun b built => ok.2 _ main b
      (assigned (legal _ main) (by rwa [build,ite_eq_right varied] at built)),fun _ => ok⟩

theorem performance (room : n ≤ 32768) (src : Source n xs) (selected : fitBooks n xs = some x)
    (rival : b.Sends n xs) : x.total + floor n ≤ price b xs + (38+4*n) := by
  obtain ⟨a,hit,_,_,bound⟩ := build_ok (depth := 15) (by decide) room (Nat.le_refl _) src
  obtain ⟨_,ok,_,win,_⟩ := found room src
  rw [selected] at ok;cases ok
  have := win a hit
  have h := (competitive room src hit rival).2
  unfold floor
  omega

end RCompress.Brotli.Write.Train
