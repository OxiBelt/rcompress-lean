import RCompress.Formats.Container.TilePrepared

namespace RCompress.Container.Tiles.Blocks.Restart.Envelope
open Wire

structure Config where
  cap : Nat
  depth : Nat
  deriving BEq, DecidableEq, Repr

def Config.Valid (p : Config) := 4 ≤ p.cap ∧ p.cap ≤ 103 ∧ 0 < p.depth ∧ p.depth ≤ 128

instance (p : Config) : Decidable p.Valid := by unfold Config.Valid;infer_instance

def head (p : Config) (w n : Nat) :=
  low 7 p.cap ++ low 7 (p.depth-1) ++ low w n

def readHead (w : Nat) (bs : Bits) : Option (Config × Nat × Bits) := do
  let (c,s) ← readLow 7 bs
  let (d,t) ← readLow 7 s
  let p : Config := ⟨c,d+1⟩
  if p.Valid then
    let (n,r) ← readLow w t
    some (p,n,r)
  else none

variable {p : Config} {w n : Nat} {xs tail : Bits}

theorem size (p : Config) (w n : Nat) : (head p w n).length = 14+w := by
  simp [head];omega

theorem header :
    readHead w xs = some (p,n,tail) ↔ p.Valid ∧ n < 2^w ∧ xs = head p w n ++ tail := by
  constructor
  · intro hit
    rw [readHead] at hit
    obtain ⟨⟨a,s⟩,first,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨b,t⟩,second,after⟩ := Option.bind_eq_some_iff.mp rest
    dsimp only at after second
    split at after
    next good =>
      obtain ⟨⟨v,l⟩,last,eq⟩ := Option.bind_eq_some_iff.mp after
      cases eq
      obtain ⟨limit,stop⟩ := readLow_iff.mp last
      refine ⟨good,limit,?_⟩
      simp only [head,(readLow_iff.mp first).2,(readLow_iff.mp second).2,
        stop,Nat.add_sub_cancel,List.append_assoc]
    next => contradiction
  · rintro ⟨ok,room,rfl⟩
    have bound := ok
    unfold Config.Valid at bound
    rw [readHead,head,List.append_assoc,List.append_assoc,
      readLow_emit (by omega)]
    simp only [Option.bind_eq_bind,Option.bind_some,readLow_emit (show p.depth-1 < 2^7 by omega),
      Nat.sub_add_cancel bound.2.2.1]
    simp [ok,readLow_emit room]

end RCompress.Container.Tiles.Blocks.Restart.Envelope

namespace RCompress.Container.Tiles.Blocks.Restart.Envelope
open Wire

def write (w : Nat) (p : Config) (rs : Plan) :=
  head p w rs.length ++ wire p.cap p.depth rs

def parse (w : Nat) (xs : Bits) : Option (Config × Plan × Bits) := do
  let (p,n,rest) ← readHead w xs
  let (gs,tail) ← Restart.parse p.cap p.depth n rest
  return (p,gs,tail)

def Legal (w : Nat) (p : Config) (rs : Plan) :=
  p.Valid ∧ rs.length < 2^w ∧ Restart.Legal p.cap p.depth rs

variable {w : Nat} {p : Config} {rs : Plan} {xs tail : Bits}

theorem language :
    parse w xs = some (p,rs,tail) ↔ Legal w p rs ∧ xs = write w p rs ++ tail := by
  constructor
  · intro hit
    rw [parse] at hit
    obtain ⟨⟨q,n,rest⟩,hdr,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨gs,last⟩,done,eq⟩ := Option.bind_eq_some_iff.mp hit
    cases eq
    obtain ⟨valid,inside,pre⟩ := header.mp hdr
    obtain ⟨ok,rfl,suffix⟩ := (Restart.exact valid.1).mp done
    exact ⟨⟨valid,inside,ok⟩,by rw [write,pre,suffix,List.append_assoc]⟩
  · rintro ⟨⟨valid,room,legal⟩,rfl⟩
    rw [write,List.append_assoc,parse]
    refine Option.bind_eq_some_iff.mpr ⟨(p,rs.length,wire p.cap p.depth rs++tail),
      header.mpr ⟨valid,room,rfl⟩,?_⟩
    exact Option.bind_eq_some_iff.mpr ⟨(rs,tail),(Restart.exact valid.1).mpr
      ⟨legal,rfl,rfl⟩,rfl⟩

def encode (w : Nat) (p : Config) (ts : Word) : Option Bits :=
  if p.Valid then
    let rs := Prepared.plan p.cap p.depth ts
    if rs.length < 2^w then some (write w p rs) else none
  else none

def decode (w : Nat) (xs : Bits) :=
  (parse w xs).map fun (_,rs,rest) => (rs.flatten.flatten,rest)

theorem inverse {ts : Word} (ok : encode w p ts = some xs) (tail : Bits) :
    decode w (xs++tail) = some (ts,tail) := by
  rw [encode] at ok
  split at ok
  next valid =>
    dsimp only at ok
    split at ok
    next room =>
      cases ok
      obtain ⟨legal,same,_⟩ := Prepared.optimal valid.1 valid.2.2.1 ts
      rw [decode,language.mpr ⟨⟨valid,room,legal⟩,rfl⟩,Option.map_some]
      simp [same,lossless]
    next => contradiction
  next => contradiction

end RCompress.Container.Tiles.Blocks.Restart.Envelope

namespace RCompress.Container.Tiles.Blocks.Restart.Envelope
open Wire

variable {p : Config} {w : Nat} {ts : Word}

theorem count (valid : p.Valid) (ts : Word) :
    (Prepared.plan p.cap p.depth ts).length ≤ span ts := by
  let rs := Prepared.plan p.cap p.depth ts
  obtain ⟨legal,eq,_⟩ := Prepared.optimal valid.1 valid.2.2.1 ts
  have parts : Slices p.depth rs := fun gs mem => (legal gs mem).2
  have le : rs.length ≤ (pack p.cap ts).length := by
    have h := Fifo.nonempty parts
    change rs.flatten = _ at eq
    rw [eq] at h
    exact h
  have blocks := Nat.le_trans le (Blocks.ceiling valid.1 ts)
  apply Nat.le_trans blocks
  have pos : 0 < p.cap-3 := by have := valid.1;omega
  apply (Nat.div_le_iff_le_mul pos).mpr
  have mul := Nat.mul_le_mul_left (span ts) pos
  rw [Nat.mul_one] at mul
  omega

theorem always (valid : p.Valid) (small : span ts < 2^w) :
    encode w p ts = some (write w p (Prepared.plan p.cap p.depth ts)) := by
  rw [encode,ite_eq_left valid]
  exact ite_eq_left (Nat.lt_of_le_of_lt (count valid ts) small)

theorem minimal (valid : p.Valid) {rs : Plan} (small : Slices p.depth rs)
    (eq : rs.flatten = pack p.cap ts) :
    (write w p (Prepared.plan p.cap p.depth ts)).length ≤ (write w p rs).length := by
  have best := (Prepared.optimal valid.1 valid.2.2.1 ts).2.2 _ small eq
  simp only [write,List.length_append,size]
  exact Nat.add_le_add_left best _

end RCompress.Container.Tiles.Blocks.Restart.Envelope
