import RCompress.Formats.Zstd.Reverse.MergePrepend
import RCompress.Formats.Zstd.Reverse.AnchorPlanning

namespace RCompress.Zstd.Backward.Fuse.Example
open LZ RCompress.Zstd.Quotient Anchor

def pre : List Token := [.lit 0,.lit 0,.copy 1 3,.lit 0,.copy 1 5,.lit 0]
def post : List Token := [.lit 0,.copy 1 4,.lit 1]
def before := pre ++ [.copy 1 34,.copy 1 33] ++ post
def after := pre ++ [.copy 1 67] ++ post
def data : Bytes := List.replicate 84 0 ++ [1]

def price (ts : List Token) := (Search.serialize ts (Anchor.choose initial ts).1).length
def bits (ts : List Token) := (tally (groups initial 0 ts)).bits

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem facts :
    Expands Group.limits [] before data ∧ Expands Group.limits [] after data ∧
    bits before = 59 ∧ bits after = 50 ∧ Joined.count before = 5 ∧ Joined.count after = 4 ∧
    Anchor.quote initial before = 19 ∧ Anchor.quote initial after = 18 ∧
    price before = 19 ∧ price after = 18 := by
  rw [← LZ.decode_iff,← LZ.decode_iff]
  decide +kernel

def Minimum (ts : List Token) (n : Nat) :=
  (∃ vs t, Realizes initial (asks 0 ts) vs t ∧ (Search.serialize ts vs).length = n) ∧
  ∀ vs t, Realizes initial (asks 0 ts) vs t → n ≤ (Search.serialize ts vs).length

theorem best {ts : List Token} (ok : Expands Group.limits [] ts data) : Minimum ts (price ts) := by
  have limit : data.length ≤ 131072 := by decide +kernel
  exact ⟨⟨_,_,Anchor.sound initial ok limit,rfl⟩,fun _ _ run => (plan ok limit run).2⟩

theorem sharp :
    bits before = bits after+9 ∧ Minimum before 19 ∧ Minimum after 18 := by
  obtain ⟨a,b,c,d,_,_,_,_,x,y⟩ := facts
  rw [c,d,← x,← y]
  exact ⟨rfl,best a,best b⟩

end RCompress.Zstd.Backward.Fuse.Example
