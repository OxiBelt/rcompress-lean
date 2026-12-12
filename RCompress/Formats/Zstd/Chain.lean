import RCompress.Formats.Zstd.Triples
import RCompress.Formats.Zstd.Reverse

namespace RCompress.Zstd.Seq
open Wire FSE

inductive Chain (ts : Tables) : States → List Sequence → Bits → Prop where
  | last {x s q a} : Active ts x s → Values s q a → Chain ts x [q] a
  | more {x s y q qs a b c} : Active ts x s → Values s q a → Moves ts x s y b →
      Chain ts y qs c → Chain ts x (q :: qs) (a ++ b ++ c)

/-- Omit the update after the last sequence, even when a cell has width zero. -/
def readChain (ts : Tables) (x : States) : Nat → Reader (List Sequence)
  | 0, _ => none
  | n+1, bs => do
    let s ← labels ts x
    let (q,tail) ← readExtras s bs
    if n = 0 then return ([q],tail)
    let (y,r) ← update ts x tail
    let (qs,rest) ← readChain ts y n r
    return (q :: qs,rest)

variable {ts : Tables} {x : States} {qs : List Sequence} {bs rest : Bits} {n : Nat}

theorem Chain.positive (ok : Chain ts x qs bs) : 0 < qs.length := by cases ok <;> simp

theorem Chain.start (ok : Chain ts x qs bs) (size : TablesSized ts) : x.Below ts := by
  cases ok with
  | last act _ => exact act.fits size
  | more act _ _ _ => exact act.fits size

theorem Chain.read (ok : Chain ts x qs bs) (rest : Bits) :
    readChain ts x qs.length (bs ++ rest) = some (qs,rest) := by
  induction ok with
  | @last x s q a act val =>
    have r := (values_exact (bs := a ++ rest) (rest := rest)).mpr ⟨_,val,rfl⟩
    simp [readChain,labels_iff.mpr act,r]
  | @more x s y q qs a b c act val next tail ih =>
    have r := (values_exact (bs := a ++ (b ++ (c ++ rest))) (rest := b ++ (c ++ rest))).mpr
      ⟨_,val,rfl⟩
    have u := (update_iff (bs := b ++ (c ++ rest)) (rest := c ++ rest) act).mpr ⟨_,next,rfl⟩
    have pos : qs.length ≠ 0 := Nat.ne_of_gt tail.positive
    simp only [List.length_cons,List.append_assoc,readChain,labels_iff.mpr act,
      Option.bind_eq_bind,Option.bind_some,r,pos,↓reduceIte,u,ih,Option.pure_def]

theorem chain_exact :
    readChain ts x n bs = some (qs,rest) ↔
    qs.length = n ∧ ∃ front, Chain ts x qs front ∧ bs = front ++ rest := by
  constructor
  · intro run
    induction n generalizing x qs bs with
    | zero => contradiction
    | succ n ih =>
      rw [readChain] at run
      obtain ⟨s,labels,run⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨⟨q,tail⟩,extras,more⟩ := Option.bind_eq_some_iff.mp run
      have active := labels_iff.mp labels
      obtain ⟨_,values,rfl⟩ := values_exact.mp extras
      dsimp only at more
      split at more
      next last =>
        cases more
        subst n
        exact ⟨rfl,_,.last active values,rfl⟩
      next =>
        obtain ⟨⟨y,after⟩,u,follow⟩ := Option.bind_eq_some_iff.mp more
        obtain ⟨⟨ls,rem⟩,read,e⟩ := Option.bind_eq_some_iff.mp follow
        cases e
        obtain ⟨_,step,rfl⟩ := (update_iff active).mp u
        obtain ⟨rfl,_,finish,rfl⟩ := ih read
        exact ⟨rfl,_,.more active values step finish,by simp⟩
  · rintro ⟨rfl,_,ok,rfl⟩
    exact ok.read _

/-- A nonempty sequences section after its mode and table descriptions. -/
def Payload (ts : Tables) (n : Nat) (qs : List Sequence) (xs : Bytes) : Prop :=
  qs.length = n ∧ ∃ x a b, Initial ts x a ∧ Chain ts x qs b ∧ xs = Reverse.finish (a ++ b)

def decodePayload (ts : Tables) (n : Nat) (xs : Bytes) : Option (List Sequence) := do
  let bits ← Reverse.read xs
  let (x,r) ← readInit ts bits
  let (qs,rest) ← readChain ts x n r
  if rest = [] then some qs else none

theorem payload_exact {xs : Bytes} :
    decodePayload ts n xs = some qs ↔ Payload ts n qs xs := by
  constructor
  · intro got
    obtain ⟨bits,header,got⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨⟨x,r⟩,init,got⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨⟨ls,tail⟩,read,more⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨a,shape,rfl⟩ := init_exact.mp init
    obtain ⟨len,b,chain,rfl⟩ := chain_exact.mp read
    dsimp only at more
    split at more
    next e =>
      cases more
      subst tail
      rw [List.append_nil] at header
      exact ⟨len,x,a,b,shape,chain,Reverse.read_iff.mp header⟩
    next => contradiction
  · rintro ⟨rfl,x,a,b,shape,chain,rfl⟩
    have init := (init_exact (bs := a ++ b) (rest := b)).mpr ⟨_,shape,rfl⟩
    have follow := chain.read []
    rw [List.append_nil] at follow
    simp only [decodePayload,Reverse.read_finish,Option.bind_eq_bind,Option.bind_some,init,
      follow,↓reduceIte]

end RCompress.Zstd.Seq
