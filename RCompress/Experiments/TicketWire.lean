import RCompress.Experiments.TicketArrival
import RCompress.Pipeline.PacketFold

namespace RCompress.Brotli.Encode.Optimal.Burst.Exhibit
open Wire PrefixCode Cache

def cmds := Late.smallTree 704 [128,160]
def library (x : List Nat) : Books :=
  let ws := widths x
  ⟨.singleton 256 65,cmds,⟨(Run.describe 64 ws).getD [],word .shorterFirst ws⟩⟩

theorem inputs (i : Slot) : ∀ k ∈ distEvents (entry i), k ∈ [0,17,18] := by
  revert i;decide +kernel

theorem support {x : List Nat} (mem : x ∈ rows) (i : Slot) :
    ∀ j ∈ distEvents (plan x i), 0 < width (widths x) j := by
  intro j seen
  rw [distEvents,plan,List.filterMap_append,List.mem_append] at seen
  rcases seen with left|right
  · exact on _ mem _ (inputs i _ left)
  · change j ∈ [(incoming x i).code] at right
    rw [List.mem_singleton.mp right,incoming,Columns.same]
    obtain ⟨_,price⟩ := choice mem i
    have h := (fromBill price).2.2
    have live := (Option.bind_eq_some_iff.mp h).choose_spec.1
    apply Nat.pos_of_ne_zero
    intro zero
    change Run.posted (width (widths x) (chosen (memo {} (bids x) prior) i).code) = some _ at live
    rw [zero] at live;contradiction

theorem sent {x : List Nat} (mem : x ∈ rows) (i : Slot) :
    Sends (Config.params {}) (library x) (plan x i) := by
  have ok : cmds.Sends 704 [160,128,128,128,128,128,128,128,128] :=
    confirms_iff.mp (by decide +kernel)
  have event : litEvents (plan x i) = [65,65,65,65] := rfl
  obtain ⟨lo,h,used⟩ := complete _ mem
  obtain ⟨_,bits,⟨⟨c,read,canon⟩,_⟩,_⟩ := Run.optimal_description lo h used
  have tags : cmdEvents (plan x i) = [160,128,128,128,128,128,128,128,128] := by
    have h : ∀ z : Slot, cmdEvents (entry z) = [160,128,128,128,128,128,128,128] := by decide +kernel
    have last : (ordinaryPacket [] 2 (incoming x i)).tag = 128 := by
      change (tagOf ⟨0,2,false⟩) = 128;decide +kernel
    rw [cmdEvents,plan,List.map_append,← cmdEvents,h,List.map_singleton,last];rfl
  rw [← tags] at ok
  refine ⟨Write.singleBook (by decide : 65 < 256) ?_,ok,c,?_,?_⟩
  · rw [event];simp
  · simp only [library,bits,Option.getD_some];exact read
  · intro k hit
    exact ⟨(canon k).1.mpr (support mem i _ hit),(canon k).2.symm⟩

def streamBytes (x : List Nat) (i : Slot) :=
  Packed.write 16 {} 22 (library x) (plan x i)

theorem decoded {x : List Nat} (mem : x ∈ rows) (i : Slot) (ctx : ContextTables) (src : Sources) :
    decode ctx src false 22 (streamBytes x i) = some (Late.repeated 22) := by
  rw [streamBytes,Packed.equivalent (mode := {}) _ _ (scheduled mem i) (sent mem i)]
  exact decode_iff.mpr ⟨by decide,stream (mode := {}) ⟨by decide,by decide⟩ output (by decide)
    (scheduled mem i) (sent mem i) ctx src⟩

end RCompress.Brotli.Encode.Optimal.Burst.Exhibit
