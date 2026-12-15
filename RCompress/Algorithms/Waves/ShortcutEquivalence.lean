import RCompress.Algorithms.Waves.PeriodicRemap
import RCompress.Algorithms.Waves.ScheduleTable

namespace RCompress.LZ.Wave.Shortcut

variable {i n q : Nat}

theorem jump (d : Nat) (pre tail : List Op) (fit : i < n) :
    parent (pre ++ (List.replicate n (.back d) ++ tail)) (pre.length+i+1) =
      pre.length+i+1-d := by
  rw [parent,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_left (by rw [List.length_replicate];exact fit),
    List.getElem?_replicate,ite_eq_left fit]

theorem chain (d : Nat) (pre tail : List Op) (fit : i < n) (room : q*d ≤ i) :
    ancestor (pre ++ (List.replicate n (.back d) ++ tail)) (q+1) (pre.length+i+1) =
      pre.length+i+1-(q+1)*d := by
  induction q generalizing i with
  | zero =>
    change parent _ (pre.length+i+1) = _
    rw [jump d pre tail fit,Nat.zero_add,Nat.one_mul]
  | succ q ih =>
    rw [Nat.succ_mul] at room
    have first := Wave.add (pre ++ (List.replicate n (.back d) ++ tail)) 1 (q+1)
      (pre.length+i+1)
    have single : ancestor (pre ++ (List.replicate n (.back d) ++ tail)) 1 (pre.length+i+1) =
        pre.length+i+1-d := jump d pre tail fit
    rw [Nat.add_comm 1, single] at first
    rw [first,show pre.length+i+1-d = pre.length+(i-d)+1 by omega,
      ih (i := i-d) (by omega) (by omega),Nat.succ_mul (q+1)]
    omega

theorem edge (t : Token) (cap : Nat) (a b left right : List Op)
    (same : a.length = b.length)
    (inside : i < t.size) :
    ∃ k, 0 < k ∧ parent (b++(spell cap t++right)) (a.length+i+1) =
      ancestor (a++(Wave.spell t++left)) k (a.length+i+1) := by
  cases t with
  | lit x =>
    change i < 1 at inside
    have eq : i = 0 := by omega
    subst i
    refine ⟨1,by decide,?_⟩
    change parent (b++(.byte x::right)) (a.length+0+1) =
      parent (a++(.byte x::left)) (a.length+0+1)
    rw [Nat.add_zero,parent,parent,List.getElem?_append_right (by omega),
      List.getElem?_append_right (by omega)]
    simp [same]
  | copy d n =>
    change i < n at inside
    have insideCopy : periods cap d i*d ≤ i := Nat.le_trans
      (Nat.mul_le_mul_right d (Nat.min_le_right ..)) (Nat.div_mul_le_self ..)
    refine ⟨periods cap d i+1,Nat.succ_pos _,?_⟩
    rw [Wave.spell,chain d a left inside insideCopy,parent,
      List.getElem?_append_right (by omega),show a.length+i-b.length = i by omega,spell,
      List.getElem?_append_left (by rw [copySize];exact inside),copy,
      List.getElem?_map,List.getElem?_range inside]
    rfl

end RCompress.LZ.Wave.Shortcut

namespace RCompress.LZ.Wave.Shortcut

theorem suffix (ts : List Token) (cap : Nat) (a b : List Op)
    (same : a.length = b.length) (j : Nat) (lo : a.length < j)
    (hi : j ≤ a.length + (Wave.program ts).length) :
    ∃ k, 0 < k ∧ parent (b++program cap ts) j = ancestor (a++Wave.program ts) k j := by
  induction ts generalizing a b with
  | nil =>
    rw [show Wave.program [] = [] from rfl,List.length_nil] at hi
    omega
  | cons x xs ih =>
    have one : Wave.program (x::xs) = Wave.spell x ++ Wave.program xs := rfl
    have two : program cap (x::xs) = spell cap x ++ program cap xs := rfl
    rw [one,List.length_append,spell_size] at hi
    rw [one,two]
    by_cases head : j ≤ a.length+x.size
    · have pos : j = a.length+(j-a.length-1)+1 := by omega
      have result := edge (i := j-a.length-1) x cap a b (Wave.program xs) (program cap xs)
        same (by omega)
      rwa [← pos] at result
    · rw [← List.append_assoc,← List.append_assoc]
      exact ih _ _ (by rw [List.length_append,List.length_append,same,spell_size,count])
        (by rw [List.length_append,spell_size];omega)
        (by rw [List.length_append,spell_size];omega)

theorem shortens (cap : Nat) (ts : List Token) :
    Shortens (Wave.program ts) (program cap ts) := by
  refine ⟨(length cap ts).symm,?_⟩
  intro j hi
  by_cases empty : j = 0
  · subst j;exact ⟨1,by decide,rfl⟩
  · exact suffix ts cap [] [] rfl j (by simp;omega) (by simpa)

end RCompress.LZ.Wave.Shortcut

namespace RCompress.LZ.Wave.Shortcut

variable {p : Limits} {h v : Bytes} {k : Nat} {ts : List Token}
    {menu : List Mode} {tasks : List Task}

theorem same (run : Expands p h ts v) (cap : Nat) (valid : Schedule menu (Wave.program ts) tasks) :
    perform menu h (program cap ts) tasks = some v :=
  ((shortens cap ts).schedule valid).execute (accurate cap run)

def replay (menu : List Mode) (f : Fee) (p : Limits) (h : Bytes) (k cap : Nat)
    (ts : List Token) : Option Bytes :=
  if check p h.length k ts then
    let xs := program (min p.window cap) ts
    (Local.plan menu f xs).bind (fun path => perform menu h xs path.tasks)
  else none

theorem correct {m : Mode} (yes : m ∈ menu) (positive : 0 < m.width)
    (f : Fee) (p : Limits) (h : Bytes) (k cap : Nat) (ts : List Token) :
    replay menu f p h k cap ts = scalarRead p h k ts := by
  rw [replay,scalarRead]
  split
  next valid =>
    obtain ⟨v,run,_⟩ := complete valid
    have live := accurate (min p.window cap) run
    obtain ⟨_,hit,_,done⟩ := DP.realize live yes positive f
    simp only [Local.exactPlan live,hit,Option.bind_some,done,Wave.accurate run]
  next => rfl

theorem cheaper (run : Expands p h ts v) (cap : Nat) {f : Fee} {z : DP.Path}
    (hit : Local.plan menu f (Wave.program ts) = some z) :
    ∃ y, Local.plan menu f (program cap ts) = some y ∧ y.cost ≤ z.cost := by
  rw [Local.exactPlan (Wave.accurate run)] at hit
  simp only [Local.exactPlan (accurate cap run)]
  exact (shortens cap ts).price hit

end RCompress.LZ.Wave.Shortcut
