import RCompress.Spec.DelayedBooks
import RCompress.Pipeline.PacketFold

namespace RCompress.Brotli.Encode.Late
open Wire

def bytes (b : Bool) (k : Nat) := Packed.write 16 {} (size k) library (schedule b k)
def realizes (b : Bool) (k : Nat) (qs : List Packet) :=
  (∃ t, Schedule (Config.params {}) {} (program b k) qs t) ∧ Sends (Config.params {}) library qs

theorem exactSchedule (b : Bool) (k : Nat) (qs : List Packet) :
    realizes b k qs ↔ qs = schedule b k := by
  rw [← unique]
  constructor
  · rintro ⟨sched,h⟩;exact ⟨sched,(permit qs).mpr h.2⟩
  · rintro ⟨⟨t,sched⟩,on⟩
    refine ⟨⟨t,sched⟩,Write.singleBook (by decide : 65 < 256) ?_,(permit qs).mp on⟩
    rw [sched.events.1]
    intro i mem
    obtain ⟨q,hit,lit⟩ := List.mem_flatMap.mp mem
    simp only [program,body,List.mem_cons,List.mem_append,List.mem_replicate,List.not_mem_nil,
      or_false] at hit
    rcases hit with rfl|⟨_,rfl⟩|rfl
    · simp [first,Phrase.literals,Write.symbols] at lit;exact lit
    · contradiction
    · contradiction

theorem equal (b : Bool) (k : Nat) :
    bytes b k = emit 16 {} (size k) library (schedule b k) := by
  obtain ⟨⟨_,plan⟩,sent⟩ := (exactSchedule b k _).mpr rfl
  exact Packed.equivalent 16 _ plan sent

theorem roundTrip (ctx : ContextTables) (src : Sources) (b : Bool) (k : Nat) (cap : k ≤ 8388599) :
    Brotli.decode ctx src false (size k) (bytes b k) = some (repeated (size k)) := by
  obtain ⟨⟨_,plan⟩,sent⟩ := (exactSchedule b k _).mpr rfl
  have len : (repeated (size k)).length = size k := List.length_replicate
  have fit : Write.fits (repeated (size k)) := by rw [Write.fits,len];unfold size;omega
  have out := stream (mode := {}) ⟨by decide,by decide⟩ (valid b k) fit plan sent ctx src
  rw [len] at out
  rw [equal,Brotli.decode_iff];exact ⟨Nat.le_of_eq len,out⟩

theorem noLookahead (k : Nat) (n : Nat) (short : n ≤ k+1)
    (pick : Nat → List Phrase → Option Packet)
    (exact : ∀ b, ∃ qs, realizes b k qs ∧
      pick (size k) ((program b k).take n) = qs.head?) : False := by
  obtain ⟨a,ha,sa⟩ := exact false
  obtain ⟨b,hb,sb⟩ := exact true
  have one := (unique ..).mpr ((exactSchedule ..).mp ha)
  have two := (unique ..).mpr ((exactSchedule ..).mp hb)
  obtain ⟨_,common,diff⟩ := delay k a b one two
  have same := congrArg (List.take n) common
  simp only [List.take_take,Nat.min_eq_left short] at same
  exact diff (by rw [← sa,← sb,same])

def bitCount (b : Bool) (k : Nat) := 111 + 2*b.toNat+k + 4*Uniform.extra (size k)

def raw (b : Bool) (k : Nat) :=
  (normal 16).wire ++ block {} (size k) library (schedule b k)

theorem prices (b : Bool) (k : Nat) : (raw b k).length = bitCount b k := by
  have middleWidth : (wire (Config.params {}) library silence).length = 1 := by decide +kernel
  have lastWidth : (wire (Config.params {}) library final).length = 4 := by decide +kernel
  have startWidth : (wire (Config.params {}) library (opening b)).length = 5+2*b.toNat := by
    cases b <;> decide +kernel
  have header : (preludeBits {} library).length = 81 := by decide +kernel
  have tail (j : Nat) : (data (Config.params {}) library (later j)).length = j+4 := by
    induction j with
    | zero => simpa [later,data] using lastWidth
    | succ j ih =>
      rw [show later (j+1) = silence::later j by simp [later,List.replicate_succ],data,
        List.flatMap_cons,List.length_append,middleWidth,← data,ih];omega
  rw [raw]
  have window : (normal 16).wire.length = 1 := rfl
  simp only [List.length_append,window,block,Uniform.finalHeader,low_length,List.length_cons,
    List.length_nil,header,schedule]
  rw [data,List.flatMap_cons,List.length_append,startWidth,← data,tail,bitCount]
  omega

theorem length (b : Bool) (k : Nat) : (bytes b k).length = (bitCount b k + 7)/8 := by
  rw [equal,emit,pack_length];exact congrArg (fun n => (n+7)/8) (prices b k)

def shared (k : Nat) := Packed.prefixBits 16 {} (size k) library ++
  (wire (Config.params {}) library keep).take 4

theorem fork (b : Bool) (k : Nat) :
    (shared k).length = 106 + 4*Uniform.extra (size k) ∧
      ∃ extra, unpack (bytes b k) = shared k ++ b :: extra := by
  constructor
  · have header : (preludeBits {} library).length = 81 := by decide +kernel
    have len : ((wire (Config.params {}) library keep).take 4).length = 4 := by decide +kernel
    have window : (normal 16).wire.length = 1 := rfl
    simp only [shared,Packed.prefixBits,List.length_append,window,Uniform.finalHeader,low_length,
      List.length_cons,List.length_nil,header,len]
    omega
  · let start := wire (Config.params {}) library (opening b)
    have bits : start = (wire (Config.params {}) library keep).take 4 ++ b :: start.drop 5 := by
      cases b <;> decide +kernel
    rw [equal,emit,unpack_pack,align,block,schedule,data,List.flatMap_cons,shared,Packed.prefixBits]
    unfold start at bits
    rw [bits]
    simp only [List.append_assoc,List.cons_append]
    exact ⟨_,rfl⟩

end RCompress.Brotli.Encode.Late
