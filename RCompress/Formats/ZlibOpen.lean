import RCompress.Core.FixedScan
import RCompress.Formats.Zlib

namespace RCompress.Zlib.Opening
open Wire

structure Settings where
  exponent : Fin 8
  preset : Bool
  deriving Repr, BEq

def settings (h : Header) : Settings :=
  ⟨⟨h.info%8,Nat.mod_lt _ (by decide)⟩,h.preset⟩

def Settings.window (s : Settings) := 2^(8+s.exponent.val)
def Settings.history (s : Settings) (d : Option Bytes) := if s.preset then d.getD [] else []

theorem window_eq {h : Header} (ok : h.Valid) : (settings h).window = h.window := by
  simp [settings,Settings.window,Header.window,Nat.mod_eq_of_lt (show h.info < 8 by have := ok.1;omega)]

def base := Scanner.fixed 2 (fun bytes => (Header.read bytes).map (settings ∘ Prod.fst))

def check (id : Option Nat) (s : Settings) : Scanner (Scanner.Shelf 4) Settings :=
  if s.preset then
    match id with
    | none => Scanner.stop none
    | some n => Scanner.fixed 4 (fun bytes => if bytes = big 4 n then some s else none)
  else Scanner.stop (some s)

def scanner (supplied : Option Bytes) := base.bind (check (supplied.map Adler.checksum))

variable {xs rest : Bytes} {s t : Settings} {d : Option Bytes}

theorem base_ok :
    base.read xs = some (s,rest) ↔
    ∃ h : Header, h.Valid ∧ xs = h.bytes++rest ∧ s = settings h := by
  rw [base,Scanner.fixed_iff]
  constructor
  · rintro ⟨pre,size,got,rfl⟩
    obtain ⟨⟨h,tail⟩,hit,eq⟩ := Option.map_eq_some_iff.mp got
    obtain ⟨ok,rfl⟩ := Header.read_iff.mp hit
    have empty : tail = [] := by simp [Header.bytes] at size;exact size
    subst tail;exact ⟨h,ok,by simp,eq.symm⟩
  · rintro ⟨h,ok,rfl,rfl⟩
    have hit : Header.read h.bytes = some (h,[]) := Header.read_iff.mpr ⟨ok,by simp⟩
    exact ⟨_,rfl,by simp [hit],rfl⟩

theorem check_ok :
    (check (d.map Adler.checksum) s).read xs = some (t,rest) ↔
      s = t ∧ ∃ seed, Seed d s.preset (s.history d) seed ∧ xs = seed++rest := by
  cases s with
  | mk exp preset =>
    cases preset with
    | false =>
      simp only [check,Bool.false_eq_true,↓reduceIte,Scanner.read_stop,Option.map_some,
        Option.some.injEq,Prod.mk.injEq]
      constructor
      · rintro ⟨rfl,rfl⟩;exact ⟨rfl,[],.bare,rfl⟩
      · rintro ⟨rfl,seed,h,rfl⟩;cases h;exact ⟨rfl,rfl⟩
    | true =>
      cases d with
      | none =>
        simp only [check,↓reduceIte,Option.map_none,Scanner.read_stop,reduceCtorEq,false_iff]
        rintro ⟨_,_,h,_⟩;cases h;contradiction
      | some dict =>
        simp only [check,↓reduceIte,Option.map_some,Scanner.fixed_iff,Adler.checksum_eq]
        constructor
        · rintro ⟨pre,len,hit,rfl⟩
          split at hit
          next yes =>
            cases hit;subst pre
            exact ⟨rfl,_,.dict rfl (beField_iff.mpr ⟨Adler.digest_bound _,rfl⟩),rfl⟩
          next => contradiction
        · rintro ⟨rfl,seed,ok,rfl⟩
          have same : Settings.history ⟨exp,true⟩ (some dict) = dict := rfl
          rw [same] at ok
          cases ok with
          | dict _ field =>
            obtain ⟨_,rfl⟩ := beField_iff.mp field
            exact ⟨_,by simp,by simp,rfl⟩

theorem chosen {b : Bool} {seed history : Bytes} (ok : Seed d b history seed) (matchB : s.preset = b) :
    s.history d = history := by
  rw [Settings.history,matchB]
  cases ok with
  | bare => rfl
  | dict eq _ => rw [eq];rfl

theorem exact :
    (scanner d).read xs = some (s,rest) ↔
      ∃ h : Header, ∃ seed, h.Valid ∧ s = settings h ∧ Seed d h.preset (s.history d) seed ∧
        xs = h.bytes ++ seed ++ rest := by
  rw [scanner,Scanner.bind_iff]
  constructor
  · rintro ⟨u,t,baseHit,hit⟩
    obtain ⟨rfl,seed,legal,rfl⟩ := check_ok.mp hit
    obtain ⟨h,valid,rfl,rfl⟩ := base_ok.mp baseHit
    exact ⟨h,seed,valid,rfl,legal,(List.append_assoc ..).symm⟩
  · rintro ⟨h,seed,valid,rfl,legal,rfl⟩
    exact ⟨settings h,seed++rest,base_ok.mpr ⟨h,valid,List.append_assoc ..,rfl⟩,
      check_ok.mpr ⟨rfl,_,legal,rfl⟩⟩

end RCompress.Zlib.Opening
