import RCompress.Spec.AuxUnique

namespace RCompress.Brotli.Run.Aux
open Wire PrefixCode

variable {s limit : Nat} {ws es : List Nat} {xs ys : Bits} {c code : Code}
  {t : Repetition} {ops : List Op}

theorem width_cover (ok : Input limit ws) (mode : s ∈ skips)
    (fit : es.length ≤ 18-s) (small : ∀ i ∈ es, i ≤ 5)
    (built : buildCL s es = some code) (on : Supported code ops) (run : Expands {} ops ws t) :
    ∃ y ∈ candidates (pieces 8 ws), y.price ≤ (witness s es code ops).length := by
  have size : s+es.length ≤ 18 := by have := skip_size mode;omega
  have bounds : Small es := fun d h => Nat.lt_succ_of_le (small d h)
  have info := known size bounds built
  have allowed := (availability info).mpr on
  obtain ⟨out,hit,better⟩ := (solve _ {} ws (by decide) ok.bound (starts ws)).cover _ _ allowed run
  let p := quote code (List.replicate s 0 ++ es)
  have good := pieces_good 8 ws ok.bound
  have paid : total p (pieces 8 ws) = some (charge p out) := by
    rw [total_bill good,hit];rfl
  obtain ⟨y,mem,cost⟩ := cover good mode size bounds built paid
  refine ⟨y,mem,?_⟩
  rw [witness,List.length_append,List.length_append,low_length,charged info allowed]
  exact Nat.le_trans cost (Nat.add_le_add_left better _)

theorem parsing (ok : Input limit ws) (same : Has c ws) (mode : s ∈ skips)
    (read : (complex limit s).run xs = some (c,[])) :
    ∃ y ∈ candidates (pieces 8 ws), y.price ≤ 2+xs.length := by
  rw [complex,Grammar.run_bind] at read
  obtain ⟨⟨code,data⟩,head,next⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨es,len,small,built,rfl⟩ := length_inverse head
  dsimp only at next
  rw [Grammar.run_bind] at next
  obtain ⟨⟨ds,tail⟩,body,done⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨complete,rfl⟩ := require done
  have eq := unique ok.last (lengths_stop body).2 (widths_eq same complete)
  subst ds
  obtain ⟨_,list,t,run,on,rfl⟩ := inverse body
  obtain ⟨y,mem,low⟩ := width_cover ok mode len small built on run
  simp only [witness,List.length_append,low_length] at low
  exact ⟨y,mem,by simp only [List.length_append,List.length_nil];omega⟩

theorem either_form (ok : Input limit ws) (same : Has c ws)
    (read : (prefixCode limit).accepts c xs) :
    (∃ tail, xs = low 2 1 ++ tail ∧ (simple limit).run tail = some (c,[])) ∨
    (∃ y ∈ candidates (pieces 8 ws), y.price ≤ xs.length) := by
  have got := (prefixCode limit).run_append read []
  rw [List.append_nil,prefixCode,Grammar.run_bind,Grammar.run_field] at got
  obtain ⟨⟨s,data⟩,header,rest⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨le,rfl⟩ := readLow_iff.mp header
  dsimp only at rest
  split at rest
  next mode =>
    subst s
    exact .inl ⟨_,rfl,rest⟩
  next other =>
    have skip : s ∈ skips := by simp [skips];omega
    rw [List.length_append,low_length]
    exact .inr (parsing ok same skip rest)

theorem shortest_complex (ok : Input limit ws) (same : Has c ws)
    (read : (prefixCode limit).accepts c xs)
    (complexForm : xs.take 2 ≠ low 2 1) (written : write ws = some ys) : ys.length ≤ xs.length := by
  rcases either_form ok same read with ⟨tail,rfl,_⟩|⟨y,mem,le⟩
  · exact False.elim (complexForm rfl)
  obtain ⟨z,hit,_,_,bound⟩ := minimum ok
  rw [written] at hit
  cases hit
  exact Nat.le_trans (bound y mem) le

end RCompress.Brotli.Run.Aux
