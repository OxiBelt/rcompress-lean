import RCompress.Formats.ZlibOpen

namespace RCompress.Zlib.Opening.Direct
open Wire

inductive Phase
  | first
  | flags (e : Fin 8)
  | identifier (e : Fin 8) (i : Fin 4)
  deriving Repr, BEq, DecidableEq

def lead (e : Fin 8) := UInt8.ofNat (16*e.val+8)

def cmf (b : UInt8) : Gate Phase Settings :=
  if ok : b.toNat%16 = 8 ∧ b.toNat/16 ≤ 7 then
    .need (.flags ⟨b.toNat/16,by omega⟩)
  else .reject

def needID (e : Fin 8) (i : Nat) : Gate Phase Settings :=
  if lt : i < 4 then .need (.identifier e ⟨i,lt⟩) else .accept ⟨e,true⟩

def enter (id : Option Bytes) (s : Settings) : Gate Phase Settings :=
  if s.preset then
    match id with
    | none => .reject
    | some _ => needID s.exponent 0
  else .accept s

def checkFlag (id : Option Bytes) (e : Fin 8) (b : UInt8) : Gate Phase Settings :=
  match Header.read [lead e,b] with
  | some (h,_) => enter id (settings h)
  | none => .reject

def reader (id : Option Bytes) : Scanner Phase Settings where
  start := .need .first
  next s b := match s with
    | .first => cmf b
    | .flags e => checkFlag id e b
    | .identifier e i =>
      if (id.getD [])[i.val]? = some b then needID e (i.val+1)
      else .reject

def scanner (d : Option Bytes) := reader (d.map fun xs => big 4 (Adler.checksum xs))

variable {id : Bytes} {d : Option Bytes} {xs rest : Bytes} {s t : Settings}

theorem readID (size : id.length = 4) (e : Fin 8) (i : Nat) (xs : Bytes) :
    (reader (some id)).fromState (needID e i) xs = some (s,rest) ↔
      s = ⟨e,true⟩ ∧ xs = id.drop i ++ rest := by
  rw [needID]
  split
  next lt =>
    have valid : i < id.length := by omega
    rw [List.drop_eq_getElem_cons valid,List.cons_append]
    cases xs with
    | nil => simp [Scanner.fromState,Scanner.feed,Scanner.finish]
    | cons b xs =>
      rw [Scanner.need_eq]
      have step : (reader (some id)).next (.identifier e ⟨i,lt⟩) b =
          if id[i] = b then needID e (i+1) else .reject := by
        simp [reader,List.getElem?_eq_getElem valid]
      rw [step]
      by_cases same : id[i] = b
      · subst b
        rw [ite_eq_left rfl,readID size e (i+1) xs,List.cons.injEq];simp
      · simp [same,Ne.symm same,Scanner.reject_eq]
  next stop =>
    rw [Scanner.accept_eq,List.drop_eq_nil_of_le (by omega)]
    simp [eq_comm]
termination_by 4-i
decreasing_by omega

theorem enter_eq (d : Option Bytes) (s : Settings) (xs : Bytes) :
    let id := d.map (fun v => big 4 (Adler.checksum v))
    (reader id).fromState (enter id s) xs = (check (d.map Adler.checksum) s).read xs := by
  by_cases preset : s.preset = true
  · cases d with
    | none => simp [enter,preset,check,Scanner.read_stop,Scanner.reject_eq]
    | some data =>
      apply Option.ext
      rintro ⟨z,r⟩
      dsimp only [Option.map_some]
      simp only [enter,preset,↓reduceIte,check]
      rw [readID (by simp),Scanner.fixed_iff]
      have eq : Settings.mk s.exponent true = s := by cases s;simp_all
      simp [eq]
      constructor
      · rintro ⟨rfl,rfl⟩
        exact ⟨_,by simp,⟨rfl,rfl⟩,rfl⟩
      · rintro ⟨_,_,⟨rfl,rfl⟩,rfl⟩;exact ⟨rfl,rfl⟩
  · simp [enter,preset,check,Scanner.read_stop,Scanner.accept_eq]

end RCompress.Zlib.Opening.Direct
