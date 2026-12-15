import RCompress.Core.Pocket
import RCompress.Core.Promotion
import RCompress.Experiments.Container
import RCompress.Formats.Container.VarintSchedule

namespace RCompress.Wire.Scanner

variable {σ τ α β : Type}

theorem right_feed (p : Scanner σ α) (f : α → Scanner τ β) (x : α)
    (t : Gate τ β) (xs : Bytes) :
    (p.bind f).feed (right x t) xs = ((f x).feed t xs).map (right x) id := by
  induction xs generalizing t with
  | nil => rfl
  | cons b bs ih =>
    cases t with
    | need t => exact ih _
    | _ => rfl

def transfer (f : α → Scanner τ β) : Gate σ α × Bytes → Gate (Both σ α τ) β × Bytes
  | (.need s,r) => (.need (.inl s),r)
  | (.reject,r) => (.reject,r)
  | (.accept x,r) => ((f x).feed (f x).start r).map (right x) id

theorem left_feed (p : Scanner σ α) (f : α → Scanner τ β)
    (s : Gate σ α) (xs : Bytes) :
    (p.bind f).feed (left f s) xs = transfer f (p.feed s xs) := by
  induction xs generalizing s with
  | nil =>
    cases s with
    | accept x => exact right_feed p f x _ _
    | _ => rfl
  | cons b bs ih =>
    cases s with
    | need t => exact ih _
    | accept x => exact right_feed p f x _ _
    | reject => rfl

theorem bind_feed (p : Scanner σ α) (f : α → Scanner τ β) (xs : Bytes) :
    (p.bind f).feed (p.bind f).start xs = transfer f (p.feed p.start xs) :=
  left_feed p f _ _

theorem filter_feed (p : Scanner σ α) (f : α → Option β) (s : Gate σ α) (xs : Bytes) :
    (p.filterMap f).feed (filterGate f s) xs = (p.feed s xs).map (filterGate f) id := by
  induction xs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    cases s with
    | need t => exact ih _
    | reject => rfl
    | accept x => cases eq : f x <;> simp [accepted,filterGate,eq,rejected]

theorem filter_start (p : Scanner σ α) (f : α → Option β) (xs : Bytes) :
    (p.filterMap f).feed (p.filterMap f).start xs = (p.feed p.start xs).map (filterGate f) id :=
  filter_feed p f _ _

end RCompress.Wire.Scanner

namespace RCompress.Wire.Scanner

variable {n cap : Nat} {xs tail : Bytes} {t : Pocket cap}

theorem pocket_left (ok : n ≤ cap) (m : Nat) (rev : Bytes) (room : m+rev.length ≤ cap)
    (hit : (pocket n ok).feed (waiting m rev room) xs = (.need t,tail)) :
    tail = [] ∧ m = xs.length+t.left+1 ∧ t.rev = xs.reverse++rev := by
  induction xs generalizing m rev with
  | nil =>
    cases m with
    | zero => rw [waiting,accepted] at hit;cases hit
    | succ k =>
      cases hit
      simp
  | cons b bs ih =>
    cases m with
    | zero => rw [waiting,accepted] at hit;cases hit
    | succ k =>
      obtain ⟨rfl,len,eq⟩ := ih k (b::rev) (by simp at room ⊢;omega) hit
      simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
      exact ⟨trivial,by omega,eq⟩

theorem pocket_incomplete (ok : n ≤ cap)
    (hit : (pocket n ok).feed (pocket n ok).start xs = (.need t,tail)) :
    tail = [] ∧ n = xs.length+t.left+1 ∧ t.rev = xs.reverse := by
  simpa using pocket_left ok n [] (by simpa) hit

end RCompress.Wire.Scanner

namespace RCompress.Container.Stream
open Wire
open Wire.Varint.Stream (Result)
open Scanner (Pocket)

abbrev Reg := Varint.Stream.Word.Reg
abbrev Phase (cap : Nat) := Scanner.Both Reg Result (Pocket cap)

def finish (p : Result) (bytes : Bytes) := (Piece.parse bytes).map (Chunk.mk p.2 p.1)

def body (cap : Nat) (p : Result) : Scanner (Pocket cap) Chunk :=
  if ok : p.1 ≤ cap then (Scanner.pocket p.1 ok).filterMap (finish p)
  else Scanner.stop none

def chunk (cap : Nat) : Scanner (Phase cap) Chunk :=
  Varint.Stream.Word.scanner.bind (body cap)

def full := 2^63-1

end RCompress.Container.Stream

namespace RCompress.Container.Stream
open Wire
open Wire.Varint.Stream (Result)

variable {cap : Nat} {c : Chunk} {xs r : Bytes} {p : Result}

theorem body_iff :
    (body cap p).read xs = some (c,r) ↔ p.1 ≤ cap ∧
      ∃ a v, xs = a++r ∧ a.length = p.1 ∧ Piece.Word v a ∧ c = ⟨p.2,p.1,v⟩ := by
  unfold body
  split
  next ok =>
    rw [Scanner.filter_iff,Scanner.pocket_eq ok]
    simp only [cut_iff,finish,Option.map_eq_some_iff,Piece.parse_iff]
    constructor
    · rintro ⟨a,⟨len,rfl⟩,v,h,rfl⟩
      exact ⟨ok,a,v,rfl,len,h,rfl⟩
    · rintro ⟨_,a,v,rfl,len,h,rfl⟩
      exact ⟨a,⟨len,rfl⟩,v,h,rfl⟩
  next no => simp [Scanner.read_stop,no]

theorem chunk_iff :
    (chunk cap).read xs = some (c,r) ↔ c.payloadSize ≤ cap ∧
      ∃ a, Chunk.Word c a ∧ xs = a++r := by
  rw [chunk,Scanner.bind_iff]
  constructor
  · rintro ⟨⟨n,b⟩,tail,front,rest⟩
    obtain ⟨h,rfl⟩ := Varint.Stream.Word.read_iff.mp front
    obtain ⟨le,z,v,rfl,len,w,rfl⟩ := body_iff.mp rest
    exact ⟨le,b++z,⟨h,z,w,len,rfl⟩,(List.append_assoc ..).symm⟩
  · rintro ⟨le,_,⟨h,z,w,len,rfl⟩,rfl⟩
    exact ⟨(c.payloadSize,c.lengthField),z++r,Varint.Stream.Word.read_iff.mpr
      ⟨h,List.append_assoc ..⟩,body_iff.mpr ⟨le,z,c.value,rfl,len,w,rfl⟩⟩

theorem all_chunks :
    (chunk full).read xs = some (c,r) ↔ ∃ a, Chunk.parser.accepts c a ∧ xs = a++r := by
  simp only [chunk_iff,Chunk.parser_iff]
  constructor
  · exact And.right
  · rintro ok
    obtain ⟨a,h,h'⟩ := ok
    exact ⟨by have := h.bounds.1;unfold full;omega,a,h,h'⟩

theorem operations (hit : (chunk cap).read xs = some (c,r)) :
    (chunk cap).calls (chunk cap).start xs = c.size := by
  have h := (chunk cap).cost (chunk cap).start xs
  rw [Scanner.accepted_iff.mp hit] at h
  obtain ⟨_,a,word,eq⟩ := chunk_iff.mp hit
  rw [eq,List.length_append,word.length] at h
  rw [eq]
  exact Nat.add_right_cancel h

end RCompress.Container.Stream

namespace RCompress.Container.Stream
open Wire
open Wire.Varint.Stream (Result)

variable {cap : Nat} {xs r : Bytes} {p : Result}
  {s : Phase cap} {t : Scanner.Pocket cap}

def Waiting : Phase cap → Bytes → Prop
  | .inl q, a => Varint.Stream.Pending a ∧ q = Varint.Stream.Word.save a
  | .inr ((n,a),u), ys => Varint.field.accepts n a ∧ n ≤ cap ∧
      ys = a++u.rev.reverse ∧ n = u.rev.length+u.left+1

theorem partial_body (hit : (body cap p).feed (body cap p).start xs = (.need t,r)) :
    p.1 ≤ cap ∧ p.1 = xs.length+t.left+1 ∧ t.rev = xs.reverse := by
  unfold body at hit
  split at hit
  next ok =>
    rw [Scanner.filter_start] at hit
    cases h : (Scanner.pocket p.1 ok).feed (Scanner.pocket p.1 ok).start xs with
    | mk g tail =>
      rw [h] at hit
      cases g with
      | need u =>
        cases hit
        exact ⟨ok,(Scanner.pocket_incomplete ok h).2⟩
      | reject => cases hit
      | accept a =>
        cases eq : finish p a <;> simp [Scanner.filterGate,eq] at hit
  next =>
    change (Scanner.stop (σ := Scanner.Pocket cap) (α := Chunk) none).feed .reject xs =
      (.need t,r) at hit
    rw [Scanner.rejected] at hit;cases hit

theorem waiting (hit : (chunk cap).feed (chunk cap).start xs = (.need s,r)) :
    Waiting s xs := by
  rw [chunk,Scanner.bind_feed] at hit
  cases h : Varint.Stream.Word.scanner.feed Varint.Stream.Word.scanner.start xs with
  | mk g tail =>
    rw [h] at hit
    cases g with
    | reject => cases hit
    | need q =>
      have had := h
      change Varint.Stream.Word.scanner.feed (.need (Varint.Stream.Word.save [])) xs = _ at had
      rw [Varint.Stream.Word.trace Varint.Stream.start_ok] at had
      cases e : Varint.Stream.scanner.feed (.need []) xs with
      | mk status u =>
        rw [e] at had
        cases status with
        | need v =>
          obtain ⟨live,rfl,rfl⟩ := Varint.Stream.reachable.mp e
          cases had
          cases hit
          exact ⟨live,rfl⟩
        | _ => cases had
    | accept pair =>
      obtain ⟨n,a⟩ := pair
      obtain ⟨length,rfl⟩ := Varint.Stream.Word.read_iff.mp (Scanner.accepted_iff.mpr h)
      rw [Scanner.transfer] at hit
      cases e : (body cap (n,a)).feed (body cap (n,a)).start tail with
      | mk status u =>
        rw [e] at hit
        cases status with
        | need v =>
          obtain ⟨le,len,rev⟩ := partial_body e
          cases hit
          exact ⟨length,le,by simp [rev],by simpa [rev] using len⟩
        | _ => cases hit

theorem cap_reject {n : Nat} {a : Bytes} (ok : Varint.field.accepts n a) (small : cap < n)
    (r : Bytes) : (chunk cap).feed (chunk cap).start (a++r) = (.reject,r) := by
  have hit : Varint.Stream.Word.scanner.read (a++r) = some ((n,a),r) :=
    Varint.Stream.Word.read_iff.mpr ⟨ok,rfl⟩
  rw [chunk,Scanner.bind_feed,Scanner.accepted_iff.mp hit,Scanner.transfer]
  simp only [body,show ¬n ≤ cap by omega,↓reduceDIte]
  rw [show (Scanner.stop (σ := Scanner.Pocket cap) (α := Chunk) none).start =
    .reject from rfl,Scanner.rejected]
  rfl

end RCompress.Container.Stream

namespace RCompress.Wire.Scanner

theorem call_limit {σ α : Type} (p : Scanner σ α) (budget : Nat)
    (bound : ∀ a t r, p.feed p.start a = (.need t,r) → a.length < budget)
    (xs : Bytes) : p.calls p.start xs ≤ min xs.length budget := by
  have cost := p.cost p.start xs
  by_cases enough : xs.length < budget
  · omega
  have len : (xs.take budget).length = budget := by rw [List.length_take];omega
  have step := p.resume p.start (xs.take budget) (xs.drop budget)
  rw [List.take_append_drop] at step
  cases h : p.feed p.start (xs.take budget) with
  | mk s r =>
    rw [h] at step
    rw [step] at cost
    cases s with
    | need t => have := bound _ _ _ h;omega
    | accept =>
      simp only [accepted,List.length_append,List.length_drop] at cost
      omega
    | reject =>
      simp only [rejected,List.length_append,List.length_drop] at cost
      omega

end RCompress.Wire.Scanner

namespace RCompress.Container.Stream
open Wire

variable {cap : Nat} {xs r : Bytes} {s : Phase cap}

def retained : Phase cap → Nat
  | .inl _ => 0
  | .inr ((_,a),t) => a.length+t.rev.length

theorem space (ok : Waiting s xs) :
    retained s ≤ xs.length ∧ xs.length < 9+min cap full := by
  rcases s with q|⟨⟨n,a⟩,u⟩
  · have := ok.1.2
    rw [retained];omega
  · obtain ⟨h,le,rfl,len⟩ := ok
    obtain ⟨top,_,limit⟩ := Varint.bound h
    rw [retained,List.length_append,List.length_reverse]
    unfold full
    omega

theorem calls (cap : Nat) (xs : Bytes) :
    (chunk cap).calls (chunk cap).start xs ≤ min xs.length (9+min cap full) :=
  Scanner.call_limit _ _ (fun _ _ _ h => (space (waiting h)).2) _

theorem countdown {a : Bytes} {n : Nat} {t : Scanner.Pocket cap}
    (hit : (chunk cap).feed (chunk cap).start xs = (.need (.inr ((n,a),t)),r)) :
    xs.length+t.left+1 = a.length+n ∧ t.rev.length < n ∧
    xs = a++t.rev.reverse ∧ r = [] := by
  obtain ⟨_,_,e,len⟩ := waiting hit
  exact ⟨by rw [e,List.length_append,List.length_reverse];omega,
    by omega,e,Scanner.exhausted hit⟩

end RCompress.Container.Stream

namespace RCompress.Container.Stream.Trials
open Wire Experiments.Box

def casesList : List (String × Bytes) :=
  (syntaxPieces.zipIdx.map fun (p,i) => ("tag-" ++ toString i,Chunk.put p ++ [3,4,5])) ++
    [("redundant",redundant.drop 5 ++ [1,2]),
     ("nine",List.replicate 8 128 ++ [0,77]),
     ("giant",List.replicate 8 255 ++ [127,1,2,3]),
     ("overflow",List.replicate 9 128 ++ [0,1]),
     ("padding-128",Chunk.put (.padding 128) ++ [10]),
     ("short", [4,0,0,0]), ("bad-padding",[4,0,0,1,0,99]),
     ("unknown",[1,11,5]),("empty",[]),("invalid-header",[2,2,5,255])]

inductive Snapshot where
  | needLength (s : Reg)
  | needBody (n : Nat) (spelling rev : Bytes) (left : Nat)
  | accepted (c : Chunk)
  | failed
  deriving BEq

def project {cap : Nat} : Gate (Phase cap) Chunk → Snapshot
  | .need (.inl x) => .needLength x
  | .need (.inr ((n,raw),t)) => .needBody n raw t.rev t.left
  | .accept c => .accepted c
  | .reject => .failed

def spec (cap : Nat) (xs : Bytes) : Option (Chunk × Bytes) := do
  let (c,_,tail) ← Chunk.parser.run xs
  if c.payloadSize ≤ cap then some (c,tail) else none

def count {cap : Nat} : Gate (Phase cap) Chunk → Nat
  | .need s => retained s
  | _ => 0

end RCompress.Container.Stream.Trials
