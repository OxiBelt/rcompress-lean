import RCompress.Spec.SingleDigits
import RCompress.Algorithms.FlatTable

namespace RCompress.Brotli.Run.Collapse
open Wire PrefixCode

def finish (limit : Nat) (c : Code) : Grammar Code := do
  let ws ← lengths c {} 32768 limit
  Grammar.requireSome (complete 15 ws)

variable {limit s : Nat} {xs rest : Bits} {c : Code}

theorem bounds (low : 0 < s) (high : s ≤ 16) : 0 < value s ∧ value s ≤ 15 := by
  by_cases eq : s = 16
  · subst s;decide
  · simp [value,show s < 16 by omega];omega

theorem legal (_low : 0 < s) (high : s ≤ 16) :
    ∃ ops t, Supported (.single s) ops ∧ Expands {} ops (flat (value s)) t := by
  by_cases eq : s = 16
  · subst s
    refine ⟨chain 8 (digits 4 256),⟨8,16,256⟩,?_,?_⟩
    · intro a h
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
      rfl
    · exact chain_ok (r := {}) (w := 8) (by decide) (by decide) (fun _ => rfl)
        (digits_spec (by decide) 256 (by decide))
  · have small : s ≤ 15 := by omega
    have h := direct_ok {} (2^s) small
    rw [value,ite_eq_left (show s < 16 by omega)]
    refine ⟨_,_,?_,h⟩
    intro a m
    have same : a = ⟨s,0⟩ := List.eq_of_mem_replicate m
    rw [same];rfl

def read (limit s : Nat) : Reader Code := fun xs =>
  if h : 0 < s ∧ s ≤ 16 then
    let w := value s
    let word := payload s
    if 2^w ≤ limit ∧ xs.take word.length = word then
      some (.regular (directAlphabet w (bounds h.1 h.2).1),xs.drop word.length)
    else none
  else none

theorem fast_valid (found : (finish limit (.single s)).run xs = some (c,rest)) :
    read limit s xs = some (c,rest) := by
  rw [finish,Grammar.run_bind] at found
  obtain ⟨⟨ws,tail⟩,ran,endCode⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨built,rfl⟩ := require endCode
  obtain ⟨size,ops,t,run,on,rfl⟩ := inverse ran
  obtain ⟨lo,hi,rfl⟩ := count run on built
  obtain ⟨pos,le⟩ := bounds lo hi
  rw [actual pos le] at built
  cases built
  rw [flat,List.length_replicate] at size
  rw [exact_payload run on hi,read,dite_eq_left ⟨lo,hi⟩]
  simp [size]

theorem slow_valid (found : read limit s xs = some (c,rest)) :
    (finish limit (.single s)).run xs = some (c,rest) := by
  rw [read] at found
  split at found
  next valid =>
    obtain ⟨pos,le⟩ := bounds valid.1 valid.2
    dsimp only at found
    split at found
    next ok =>
      cases found
      obtain ⟨cap,start⟩ := ok
      obtain ⟨ops,t,on,run⟩ := legal valid.1 valid.2
      have length : (flat (value s)).length ≤ limit := by rw [flat,List.length_replicate];exact cap
      have closed : Closed (flat (value s)) := by
        simp [Closed,flat,List.getLast?_replicate,Nat.ne_of_gt pos]
      have letters := run.read on length closed (xs.drop (payload s).length)
      obtain ⟨ok,full⟩ := filled pos le
      rw [exact_payload run on valid.2,mass_eq ok.2,full] at letters
      have eq := List.take_append_drop (payload s).length xs
      rw [start] at eq
      rw [eq] at letters -- normalize input
      simp only [finish,Grammar.run_bind,letters,Option.bind_some,Grammar.requireSome,actual pos le,
        Grammar.run_pure]
    next => contradiction
  next => contradiction

theorem same (limit s : Nat) : read limit s = (finish limit (.single s)).run := by
  funext xs
  apply Option.ext
  rintro ⟨c,rest⟩
  exact ⟨slow_valid,fast_valid⟩

end RCompress.Brotli.Run.Collapse
