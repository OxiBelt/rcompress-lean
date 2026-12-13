import RCompress.Pipeline.Packets

namespace RCompress.LZ.Tape

def output (ts : List Token) := (ts.map Token.size).sum

def loads (pending : Nat) : Token → Nat
  | .lit _ => 0
  | .copy d n => headCount pending d n

def reads (available : Nat) : List Token → Nat
  | [] => 0
  | t::ts => loads available t + reads (available+t.size) ts

def writes (window : Nat) (ts : List Token) := min window (output ts)

variable {h xs : Bytes} {p : Limits} {ts : List Token} {j k : Nat}

theorem output_eq (path : Expands p h ts xs) : output ts = xs.length := by
  induction path with
  | nil => rfl
  | cons step _ ih =>
    rw [List.length_append,step.size,← ih]
    rfl

theorem bytes_append (a b : List Token) : output (a++b) = output a + output b := by
  simp [output]

theorem reads_mono (ts : List Token) (le : j ≤ k) : reads k ts ≤ reads j ts := by
  induction ts generalizing j k with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    rw [reads,reads]
    refine Nat.add_le_add ?_ (ih (Nat.add_le_add_right le _))
    cases t <;> simp only [loads,headCount] <;> omega

theorem reads_append (j : Nat) (a b : List Token) :
    reads j (a++b) = reads j a + reads (j+output a) b := by
  induction a generalizing j with
  | nil => simp [reads,output]
  | cons t ts ih =>
    rw [List.cons_append,reads,ih,reads]
    simp [output,Nat.add_assoc]

theorem reads_bound (ts : List Token) (j : Nat) :
    reads j ts ≤ output ts := by
  induction ts generalizing j with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    rw [reads]
    change _ ≤ t.size + output ts
    refine Nat.add_le_add ?_ (ih _)
    cases t <;> simp [Token.size,loads,headCount] <;> omega

theorem fuse (w : Nat) (a b : List Token) :
    reads 0 (a++b) ≤ reads 0 a + reads 0 b ∧
    writes w (a++b) ≤ writes w a + writes w b := by
  rw [reads_append]
  refine ⟨Nat.add_le_add_left (reads_mono _ (Nat.zero_le _)) _,?_⟩
  unfold writes;rw [bytes_append];omega

theorem packet_lower (w : Nat) (chunks : List (List Token)) :
    reads 0 chunks.flatten ≤ (chunks.map (reads 0)).sum ∧
    writes w chunks.flatten ≤ (chunks.map (writes w)).sum := by
  induction chunks with
  | nil => simp [reads,writes,output]
  | cons ts rest ih =>
    obtain ⟨r,s⟩ := fuse w ts rest.flatten
    simp only [List.flatten_cons,List.map_cons,List.sum_cons]
    exact ⟨Nat.le_trans r (Nat.add_le_add_left ih.1 _),Nat.le_trans s (Nat.add_le_add_left ih.2 _)⟩

theorem best_possible (w : Nat) (chunks : List (List Token)) :
    let cost := fun ts => reads 0 ts + writes w ts
    cost chunks.flatten ≤ (chunks.map cost).sum := by
  have le := packet_lower w chunks
  have eq : (chunks.map (fun ts => reads 0 ts + writes w ts)).sum =
      (chunks.map (reads 0)).sum + (chunks.map (writes w)).sum := by
    induction chunks with
    | nil => rfl
    | cons a as ih =>
      have := ih (packet_lower w as)
      simp only [List.map_cons,List.sum_cons];omega
  dsimp only;rw [eq];omega

theorem exact_switch (d n j : Nat) :
    headCount j d n + (n-headCount j d n) = n := by unfold headCount;omega

end RCompress.LZ.Tape
