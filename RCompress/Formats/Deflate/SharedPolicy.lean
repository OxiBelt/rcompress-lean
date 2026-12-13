import RCompress.Formats.Deflate.SharedIndex

namespace RCompress.Deflate.Split
open LZ Bellman RCompress.Deflate.Dynamic Reprice

structure Draft where
  tokens : List Token
  book : Books
  header : Wire.Bits

def Draft.piece (s : Draft) := Piece.dynamic s.book s.header s.tokens
def Draft.score (s : Draft) := Reprice.size s.book s.header s.tokens

def train (ts : List Token) : Draft :=
  let b := Training.train ts
  ⟨ts,b,Reprice.coder.encode b⟩

def prefer (a b : Draft) := if b.score < a.score then b else a

namespace Index

structure Offered (x : Index) (i n : Nat) (s : Draft) : Prop where
  route : x.route i n s.tokens
  active : Ready s.book.ll s.book.dd s.tokens
  head : HeaderSpec .complete s.book s.header

variable {x : Index} {i n : Nat} {s a b : Draft} {ts : List Token}

theorem Offered.valid (ok : x.Inside i n) (h : x.Offered i n s) :
    Valid (LZ.before x.g.input i) (x.text i n) s.piece :=
  ⟨ok.expands h.route,h.head,h.active⟩

theorem trained (ok : x.Inside i n) (r : x.route i n ts) : x.Offered i n (train ts) :=
  ⟨r,Training.trained (ok.expands r),Reprice.coder.ok _ (Training.counts _) (Training.legal _)⟩

theorem favored (left : x.Offered i n a) (right : x.Offered i n b) :
    x.Offered i n (Split.prefer a b) ∧
      (Split.prefer a b).score = min a.score b.score := by
  rw [Split.prefer];split
  · exact ⟨right,by omega⟩
  · exact ⟨left,by omega⟩

def pass (x : Index) (i n : Nat) (s : Draft) : Policy → Draft
  | .strict =>
    let ts := x.path i n s.book (limit i n)
    Split.prefer {s with tokens := ts} (train ts)
  | .explore fee =>
    Split.prefer s (train (x.path i n s.book fee))

theorem improvement (ok : x.Inside i n) (active : x.Offered i n s) (policy : Policy) :
    x.Offered i n (x.pass i n s policy) ∧ (x.pass i n s policy).score ≤ s.score := by
  cases policy with
  | explore z =>
    obtain ⟨valid,eq⟩ := favored active (trained ok (ok.path_ok s.book z).1)
    exact ⟨valid,eq.symm ▸ Nat.min_le_left ..⟩
  | strict =>
    let z := limit i n
    let next := x.path i n s.book z
    obtain ⟨hit,small⟩ := ok.path_ok s.book z
    have enabled := ok.support active.route active.active
    have f : x.Offered i n {s with tokens := next} := ⟨hit,enabled,active.head⟩
    obtain ⟨valid,eq⟩ := favored f (trained ok hit)
    refine ⟨valid,Nat.le_trans (Nat.le_of_eq eq) (Nat.le_trans (Nat.min_le_left ..) ?_)⟩
    change Reprice.size s.book s.header next ≤ Reprice.size s.book s.header s.tokens
    rw [size_eq _ enabled,size_eq _ active.active,payload enabled z,payload active.active z]
    exact Nat.add_le_add_left (Nat.add_le_add_right (small _ active.route) _) _

def optimize (x : Index) (i n : Nat) (actions : List Policy) (ts : List Token) :=
  actions.foldl (x.pass i n) (train ts)

theorem solved (ok : x.Inside i n) (r : x.route i n ts) (actions : List Policy) :
    x.Offered i n (x.optimize i n actions ts) ∧
    (x.optimize i n actions ts).score ≤ (train ts).score := by
  have go (ys : List Policy) (u : Draft) (o : x.Offered i n u) :
      x.Offered i n (ys.foldl (x.pass i n) u) ∧ (ys.foldl (x.pass i n) u).score ≤ u.score := by
    induction ys generalizing u with
    | nil => exact ⟨o,Nat.le_refl _⟩
    | cons y ys ih =>
      obtain ⟨valid,le⟩ := improvement ok o y
      obtain ⟨rest,small⟩ := ih _ valid
      exact ⟨rest,Nat.le_trans small le⟩
  exact go _ _ (trained ok r)

end Index
end RCompress.Deflate.Split
