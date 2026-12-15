import RCompress.Algorithms.Waves.WaveOracle

namespace RCompress.LZ.Wave

variable {menu : List Mode} {m : Mode} {xs ys : List Op} {ts us : List Task} {n i : Nat}

theorem sub (ok : Allows m xs) (pos : 0 < n) (cap : n ≤ xs.length) :
    Allows m (xs.take n) := by
  have full : Allows m (slice xs 0 xs.length) := by simpa [slice]
  exact smaller (Nat.le_refl _) full (Nat.le_refl _) pos cap

theorem Schedule.truncate (ok : Schedule menu xs ts) (n : Nat) :
    ∃ us, Schedule menu (xs.take n) us ∧ List.IsPrefix (us.map Task.mode) (ts.map Task.mode) := by
  induction ok generalizing n with
  | nil => exact ⟨[],by simp [empty],⟨[],rfl⟩⟩
  | @issue x y m rest yes allowed _ ih =>
    by_cases zero : n = 0
    · subst n
      exact ⟨[],by simp [empty],⟨_,rfl⟩⟩
    by_cases stop : n ≤ x.length
    · rw [List.take_append_of_le_length stop]
      refine ⟨[⟨m,(x.take n).length⟩],?_,⟨rest.map Task.mode,rfl⟩⟩
      simpa using Schedule.issue yes (sub allowed (by omega) stop) (Schedule.nil (menu := menu))
    · obtain ⟨us,valid,tail,eq⟩ := ih (n-x.length)
      rw [List.take_append,List.take_of_length_le (show x.length ≤ n by omega)]
      exact ⟨_,Schedule.issue yes allowed valid,tail,by simp only [List.map_cons,List.cons_append,eq]⟩

theorem noMore (h : List.IsPrefix (us.map Task.mode) (ts.map Task.mode)) (f : Fee) :
    bill f us ≤ bill f ts := by
  obtain ⟨tail,eq⟩ := h
  have cost (xs : List Task) : bill f xs = ((xs.map Task.mode).map f).sum := by
    rw [List.map_map];rfl
  rw [cost,cost,← eq,List.map_append,List.sum_append];omega

theorem Schedule.join (a : Schedule menu xs ts) (b : Schedule menu ys us) :
    Schedule menu (xs++ys) (ts++us) := by
  induction a with
  | nil => exact b
  | issue yes allow _ ih =>
    rw [List.append_assoc,List.cons_append]
    exact .issue yes allow ih

theorem Schedule.last (ok : Schedule menu xs ts) (long : xs ≠ []) :
    ∃ a b m pre, xs = a++b ∧ ts = pre++[⟨m,b.length⟩] ∧ m ∈ menu ∧
      Schedule menu a pre ∧ Allows m b := by
  induction ok with
  | nil => contradiction
  | @issue x y m rest yes allowed tail ih =>
    by_cases done : y = []
    · subst y
      obtain rfl := empty.mp tail
      exact ⟨[],x,m,[],by simp,rfl,yes,.nil,allowed⟩
    · obtain ⟨u,v,mode,pre,rfl,rfl,mem,plan,price⟩ := ih done
      exact ⟨x++u,v,mode,_,by rw [List.append_assoc],List.cons_append.symm,mem,
        .issue yes allowed plan,price⟩

end RCompress.LZ.Wave

namespace RCompress.LZ.Wave

variable {menu : List Mode} {m : Mode} {xs : List Op} {ts : List Task} {i e : Nat}

theorem together (xs : List Op) (le : i ≤ e) :
    xs.take i ++ slice xs i e = xs.take e := by
  have h := List.take_append_drop i (xs.take e)
  rw [List.take_take,Nat.min_eq_left le] at h
  exact h

theorem finishAt (ok : Schedule menu (xs.take i) ts) (modes : m ∈ menu)
    (endAt : e ≤ xs.length) (legal : earliest xs m e ≤ i) (short : i < e) :
    Schedule menu (xs.take e) (ts++[⟨m,e-i⟩]) := by
  have valid := (interval endAt).mpr ⟨legal,short⟩
  have tail := Schedule.issue modes valid (Schedule.nil (menu := menu))
  rw [List.append_nil,sizeOfSlice _ _ endAt] at tail
  rw [← together xs (Nat.le_of_lt short)]
  exact ok.join tail

theorem lastAt (ok : Schedule menu (xs.take e) ts) (pos : 0 < e) (endAt : e ≤ xs.length) :
    ∃ i m pre, m ∈ menu ∧ earliest xs m e ≤ i ∧ i < e ∧
      Schedule menu (xs.take i) pre ∧ ts = pre++[⟨m,e-i⟩] := by
  have len : (xs.take e).length = e := by rw [List.length_take,Nat.min_eq_left endAt]
  obtain ⟨a,b,m,pre,eq,steps,mem,yes,live⟩ := ok.last (List.length_pos_iff.mp (by omega))
  have size : a.length+b.length = e := by rw [← List.length_append,← eq,len]
  have le : a.length ≤ e := by omega
  have front : xs.take a.length = a := by
    have take := congrArg (List.take a.length) eq
    rwa [List.take_left,List.take_take,Nat.min_eq_left le] at take
  have rest : slice xs a.length e = b := by rw [slice,eq,List.drop_left]
  have pair := (interval (m := m) (s := a.length) endAt).mp (by rw [rest];exact live)
  exact ⟨a.length,m,pre,mem,pair.1,pair.2,by rw [front];exact yes,
    by rw [show e-a.length = b.length by omega];exact steps⟩

end RCompress.LZ.Wave

namespace RCompress.LZ.Wave

variable {menu : List Mode} {xs : List Op} {i e : Nat} {ts : List Task}

theorem shrink (ok : Schedule menu (xs.take e) ts) (le : i ≤ e) :
    ∃ us, Schedule menu (xs.take i) us ∧ ∀ f, bill f us ≤ bill f ts := by
  obtain ⟨us,valid,h⟩ := ok.truncate i
  rw [List.take_take,Nat.min_eq_left le] at valid
  exact ⟨us,valid,noMore h⟩

theorem relocate (ok : Schedule menu (xs.take e) ts) (pos : 0 < e) (endAt : e ≤ xs.length) :
    ∃ m ∈ menu, ∃ pre, let l := earliest xs m e
      l < e ∧ Schedule menu (xs.take l) pre ∧
      Schedule menu (xs.take e) (pre++[⟨m,e-l⟩]) ∧
      ∀ f, bill f pre + f m ≤ bill f ts := by
  obtain ⟨i,m,p,mem,le,lt,head,rfl⟩ := lastAt ok pos endAt
  obtain ⟨us,valid,cheap⟩ := shrink head le
  have earlier := Nat.lt_of_le_of_lt le lt
  refine ⟨m,mem,us,earlier,valid,finishAt valid mem endAt (Nat.le_refl _) earlier,?_⟩
  intro f
  rw [appended]
  exact Nat.add_le_add_right (cheap _) _

end RCompress.LZ.Wave
