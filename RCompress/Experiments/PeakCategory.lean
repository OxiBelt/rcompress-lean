import RCompress.Cost.CodingLimit
import RCompress.Experiments.TallBook

namespace RCompress.Brotli.Limit.Peak
open Wire PrefixCode Run Run.Aux

def treeOf (ws : List Nat) := (Brotli.complete 15 ws).getD (.single 0)

variable {n i : Nat} {ws : List Nat}

theorem tree_eq (ok : Input n ws) : treeOf ws = book ok := by rw [treeOf,fill_book ok];rfl

theorem header_read (ok : Input n ws) (r : Bits) :
    (prefixCode n).run (bits ws ++ r) = some (treeOf ws,r) := by
  rw [tree_eq ok];exact Grammar.run_append _ (sharp ok).1 r

theorem word_length (ok : Input n ws) (i : Nat) :
    ((treeOf ws).word i).length = width ws i := by
  rw [tree_eq ok];exact book_size ..

theorem book_active (ok : Input n ws) (live : 0 < width ws i) :
    (treeOf ws).Active i := by rw [tree_eq ok];exact live

theorem pair_ready (small : i+1 < n) : (treeOf (pair n i)).Active i :=
  book_active (paired small) (by rw [left];decide)

theorem pair_size (small : i+1 < n) : ((treeOf (pair n i)).word i).length = 1 :=
  (word_length (paired small) i).trans left

theorem pair_cost (small : i+1 < n) : (bits (pair n i)).length = allowance n :=
  length small

def countLengths := List.range' 1 15 ++ List.replicate 10 0 ++ [15]

theorem completeCounts : Input 26 countLengths := by
  refine ⟨by decide,?_,by decide +kernel,?_⟩
  · have good : countLengths.all (· ≤ 15) = true := by decide +kernel
    simpa using good
  · unfold Closed;decide +kernel

def typeCode := treeOf (pair 258 1)
def countCode := treeOf countLengths

def largeCategory : Category := {size := 256,codes := some ⟨typeCode,countCode⟩,remaining := 16625}

def startCount := countCode.word 25 ++ low 24 0

def catBits := putSmallCount 256 ++ (bits (pair 258 1) ++ (bits countLengths ++ startCount))

theorem countRead (r : Bits) :
    (blockCount countCode).run (startCount ++ r) = some (16625,r) := by
  have active : countCode.Active 25 := book_active completeCounts (by decide +kernel)
  have shape : (band blockCounts blocks_ok 25).accepts 16625 (low 24 0) :=
    ⟨⟨16625,16793840,24⟩,by decide,by decide,by decide,(field_iff.mpr ⟨by decide,rfl⟩)⟩
  rw [blockCount,Grammar.run_bind,startCount,List.append_assoc,Code.consume active,Option.bind_some]
  exact Grammar.run_append _ shape _

theorem catRead (r : Bits) : category.run (catBits ++ r) = some (largeCategory,r) := by
  simp only [catBits,List.append_assoc,category,Grammar.run_bind,
    small_emit (by decide : 1 ≤ 256) (by decide),Option.bind_some,
    show ¬256 = 1 by decide,↓reduceIte,header_read (paired (by decide : 1+1 < 258)),
    header_read completeCounts,← show countCode = treeOf countLengths from rfl,countRead]
  rfl

theorem catSize : catBits.length = categoryBits := by
  have costs := (sharp completeCounts).2
  have counter : (countCode.word 25).length = 15 := (word_length completeCounts 25).trans rfl
  simp only [catBits,startCount,List.length_append,pair_cost (by decide : 1+1 < 258),
    costs,counter,low_length]
  decide +kernel

end RCompress.Brotli.Limit.Peak
