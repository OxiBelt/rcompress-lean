import RCompress.Cost.CutSearch
import RCompress.Formats.Brotli.Resume.Monotone
import RCompress.Formats.Container.Roundtrip

namespace RCompress.Brotli.Resume
open Wire

def sensor (limit target : Nat) : Cuts.Machine Cursor where
  feed c xs := fastFeed c limit xs
  hit c := c.available target
  append := by
    intro c a b
    simp only [fastFeed_eq,Cursor.feed_append]
  stable := by
    intro c ok input
    rw [fastFeed_eq];exact Cursor.available_mono ok _ _

def findCut (ctx : ContextTables) (src : Sources) (ext : Bool) (limit target : Nat) (wire : Bytes) :=
  if target = 0 then Cuts.Answer.mk 0 0 0
  else (sensor limit target).search (start ctx src ext) wire

variable {ctx : ContextTables} {src : Sources} {ext : Bool} {wire out : Bytes}
  {limit target i : Nat}

theorem detect (ctx : ContextTables) (src : Sources) (ext : Bool) (limit target : Nat)
    (wire : Bytes) (i : Nat) :
    (sensor limit target).check (start ctx src ext) wire i =
    ((start ctx src ext).feed limit (wire.take i)).available target := by
  simp only [Cuts.Machine.check,sensor,fastFeed_eq]

theorem no_input (pos : 0 < target) :
    ((start ctx src ext).feed limit []).available target = false := by
  have empty : (start ctx src ext).feed limit [] = start ctx src ext :=
    pump_none (s := .start ..) rfl
  rw [empty]
  simp [Cursor.available,start,Stage.produced,Nat.not_le_of_gt pos,peek]

theorem cut_iff (bound : i ≤ wire.length) :
    ((start ctx src ext).feed limit (wire.take i)).available target = true ↔
      (findCut ctx src ext limit target wire).index ≤ i := by
  rw [findCut]
  split
  next zero => simp [zero,Cursor.available]
  next pos =>
    obtain ⟨lower,_,cases⟩ := (sensor limit target).search_exact (start ctx src ext) wire
    cases i with
    | zero =>
      rw [List.take_zero,no_input (Nat.pos_of_ne_zero pos)]
      exact iff_of_false (by decide) (Nat.not_le_of_gt lower)
    | succ i => rw [← detect];exact cases _ (by omega) bound

theorem cut_exists (stream : Stream ctx src ext wire out) (budget : out.length ≤ limit)
    (fit : target ≤ out.length) : (findCut ctx src ext limit target wire).index ≤ wire.length := by
  apply (cut_iff (Nat.le_refl _)).mp
  rw [List.take_length]
  have endEq := decode_iff.mpr ⟨budget,stream⟩
  obtain ⟨h,r,state,_,rfl⟩ := end_iff.mp endEq
  rw [state,Cursor.available]
  simp only [Stage.produced]
  rw [Array.length_toList] at fit
  exact ite_eq_left fit

theorem find_cost (ctx : ContextTables) (src : Sources) (ext : Bool)
    (limit target : Nat) (wire : Bytes) :
    let result := findCut ctx src ext limit target wire
    result.bytes ≤ wire.length ∧ result.tests ≤ wire.length.log2+1 := by
  simp only [findCut]
  split
  · exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  · exact ⟨(Cuts.Machine.traffic ..).2,Cuts.Machine.logarithmic ..⟩

end RCompress.Brotli.Resume

namespace RCompress.Container.Channel
open Brotli.Resume

variable {ctx : Brotli.ContextTables} {src : Brotli.Sources} {ext : Bool} {a b out : Bytes}
  {k n : Nat}

theorem split (stream : Brotli.Stream ctx src ext (a ++ b) out) (budget : out.length ≤ k)
    (fit : n ≤ out.length) (timely : ((start ctx src ext).feed k a).available n = true) :
    ∃ first second,
      Cut k (init ctx src ext) a n first (out.take n) ∧
      Cut k first b (out.length-n) second (out.drop n) ∧ second.Closed := by
  let initial := start ctx src ext
  let mid := initial.feed k a
  let final := mid.feed k b
  have valid : (initial.feed k (a ++ b)).finish = some out := decode_iff.mpr ⟨budget,stream⟩
  rw [Cursor.feed_append] at valid
  have cap : initial.stage.demand ≤ k := Nat.zero_le _
  have one : Delivered k initial a mid := (delivered_iff cap).mp (fastFeed_eq ..)
  have two : Delivered k mid b final := (delivered_iff one.2.1).mp (fastFeed_eq ..)
  obtain ⟨pre,offer⟩ := Cursor.available_iff.mp timely
  have early : pre = out.take n := offer.agrees one.2.1 valid
  refine ⟨⟨mid,n⟩,⟨final,out.length⟩,
    ⟨cap,one,(Nat.zero_add _).symm,pre,by rw [show (init ctx src ext).sent = 0 from rfl,Nat.zero_add];exact offer,early.symm⟩,
    ⟨one.2.1,two,(Nat.add_sub_of_le fit).symm,out,?_,rfl⟩,⟨_,valid,rfl⟩⟩
  · change final.Offered (n+(out.length-n)) out
    rw [Nat.add_sub_of_le fit]
    have complete : final.finish = some out := valid
    obtain ⟨h,r,eq,_,back⟩ := end_iff.mp complete
    rw [eq,back]
    exact Cursor.committed _ List.prefix_rfl

end RCompress.Container.Channel
