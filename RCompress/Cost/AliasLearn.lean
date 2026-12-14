import RCompress.Algorithms.AliasTrain

namespace RCompress.Deflate.Variant.Learn
open LZ Wire PrefixCode RCompress.Deflate.Dynamic

theorem offsets (mode : Bool) (ts : List Token) :
    Training.right (sample mode ts) = Training.right ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [show sample mode (t::ts) = mapToken mode t::sample mode ts by rfl]
    cases t <;>
      simp only [Training.right,List.filterMap_cons,mapToken,Training.offset] at ih ⊢ <;> rw [ih]

theorem distances (mode : Bool) (ts : List Token) :
    (book mode ts).distances = (Training.train ts).distances := by
  simp only [book,Training.train,Training.ddCount,offsets]

theorem extras (ts : List Token) :
    Training.extras (sample true ts) = Training.extras ts + 5 * count258 ts := by
  have hi : (Band.selected lengths 258).width = 0 := by decide +kernel
  have lo : (Band.selected lengths 257).width = 5 := by decide +kernel
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [show sample true (t::ts) = mapToken true t::sample true ts by rfl]
    cases t with
    | lit => simp only [Training.extras,List.map_cons,List.sum_cons,count258,mapToken,
          Training.extra] at ih ⊢;omega
    | copy d n =>
      by_cases eq : n = 258
      · subst n
        simp only [Training.extras,List.map_cons,List.sum_cons,count258,mapToken,
          Training.extra,↓reduceIte,true_and,hi,lo] at ih ⊢
        omega
      · simp only [Training.extras,List.map_cons,List.sum_cons,count258,mapToken,
          Training.extra,eq,↓reduceIte,and_false] at ih ⊢
        omega

def charge (ts : List Token) :=
  PrefixCode.bill (Training.train ts).literals (Training.left ts)

def common (ts : List Token) :=
  PrefixCode.bill (Training.train ts).distances (Training.right ts) + Training.extras ts

theorem regular (ts : List Token) : (data false ts).length = charge ts + common ts := by
  rw [normal,Training.body_price,charge,common,Nat.add_assoc]

theorem variant (ts : List Token) :
    (data true ts).length = charge (sample true ts) + 5 * count258 ts + common ts := by
  rw [data,measure,Training.body_price,distances,offsets,extras,charge,common,book]
  omega

def select (ts : List Token) :=
  decide (charge (sample true ts) + 5 * count258 ts < charge ts)

theorem decide_by_charge (ts : List Token) : select ts = mode ts := by
  simp only [select,mode,regular,variant,Nat.add_lt_add_iff_right]

end RCompress.Deflate.Variant.Learn
