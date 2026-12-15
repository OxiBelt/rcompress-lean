import RCompress.Algorithms.Waves.BoundedIssue

namespace RCompress.LZ.Wave.Rebase.Buffer

variable {α : Type} (emit : α → UInt8 → α) {menu : List Mode} {cap : Nat}
    {h part : Bytes} {tasks : List Task} {m : Mode} {xs : List Op}

theorem fill (before : List Op) (s : α) (live : 0 < xs.length)
    (yes : m ∈ menu) (fits : before.length+xs.length ≤ m.width)
    (done : materialize (retain cap h) (before++xs) m.stages = some part) :
    xs.foldl (push emit menu cap)
      (some ⟨retain cap h,⟨m,before.length+xs.length⟩::tasks,before.length,before.reverse,s⟩) =
      some (start cap (h++part) tasks (part.foldl emit s)) := by
  induction xs generalizing before with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.foldl_cons,push,Option.bind_some,advance]
    simp only [List.length_cons] at fits ⊢
    rw [ite_eq_left (And.intro (Or.inr yes) ⟨fits,by omega⟩)]
    cases xs with
    | nil =>
      rw [List.length_nil,ite_eq_right (by omega)]
      rw [List.reverse_cons,List.reverse_reverse,done,Option.map_some,List.foldl_nil]
      simp only [start,retain_append]
    | cons y ys =>
      have tail : 0 < (y::ys).length := Nat.succ_pos _
      have eq : (before++[x]).length = before.length+1 := by simp
      have ready := ih (before++[x]) tail (by rw [eq];omega)
        (by rw [List.append_assoc];exact done)
      rw [ite_eq_left (by omega),List.foldl_cons]
      rw [eq,List.reverse_append,List.reverse_singleton,List.singleton_append,
        show before.length+1+(y::ys).length = before.length+((y::ys).length+1) by omega,
        List.foldl_cons] at ready
      exact ready

end RCompress.LZ.Wave.Rebase.Buffer

namespace RCompress.LZ.Wave.Rebase.Buffer

variable {α : Type} (emit : α → UInt8 → α) {menu : List Mode} {cap : Nat}
    {h out : Bytes} {tasks : List Task} {m : Mode} {xs : List Op}

theorem issue (s : α) (yes : m ∈ menu) (legal : Allows m xs) (room : demand xs ≤ cap)
    (run : execute h xs = some out) :
    xs.foldl (push emit menu cap) (some (start cap h (⟨m,xs.length⟩::tasks) s)) =
      some (start cap (h++out) tasks (out.foldl emit s)) := by
  have live : execute (retain cap h) xs = some out := (suffix room).trans run
  have done := (finished live m.stages).mpr legal.2.2
  have got := fill (tasks := tasks) emit [] s legal.1 yes
    (by simp only [List.length_nil,Nat.zero_add];exact legal.2.1) done
  rw [List.length_nil,Nat.zero_add] at got
  exact got

theorem complete (s : α) (valid : Schedule menu xs tasks) (room : demand xs ≤ cap)
    (run : execute h xs = some out) :
    xs.foldl (push emit menu cap) (some (start cap h tasks s)) =
      some (start cap (h++out) [] (out.foldl emit s)) := by
  induction valid generalizing h s out with
  | nil =>
    cases run
    rw [List.foldl_nil,List.foldl_nil,List.append_nil]
  | issue yes legal _ ih =>
    obtain ⟨first,last,ok,tail,rfl⟩ := Wave.split run
    have ⟨head,rest⟩ := space room
    rw [List.foldl_append,issue emit _ yes legal head ok,ih _ rest tail,
      List.append_assoc,List.foldl_append]

end RCompress.LZ.Wave.Rebase.Buffer
