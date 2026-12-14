import RCompress.Experiments.RealList
import RCompress.Formats.Shared.Split

namespace RCompress.Shared.Group.Real
open Wire Brotli Retention Common Resize

def localWire (n : Nat) : Input :=
  let w := Window.mk 13 false
  let seed := rawBlock w.wire.length (List.replicate n 67)
  ⟨pack (w.wire ++ (seed ++ Split.single true n 4)),n+4⟩

def localClient (d n : Nat) := Client.source 13 24 d [⟨n,n⟩]

theorem local_run {e : Environment} {h out : History} {n : Nat}
    (mode : e.large = false) (p : Nat)
    (pos : h.bytes.size = n) (step : Split.Step e h n 4 out) :
    Tracked e p h out (Split.single true n 4) [⟨n,n⟩] none := by
  let i : Instruction := ⟨[],some (Split.link e h n 4),{}⟩
  have allow := One.ordinary step.pos step.cap
  have legal := One.valid step.lo step.hi
  have yes := Split.read_entry e h step.pos allow (by decide : 0 < 4) legal
  have action : Applies e h i out := by
    change CopySpec e (h.put []) _ _
    simpa [History.put] using step.action
  have done : Traced e (One.code n 4) i.categories out
      (4-(out.bytes.size-h.bytes.size)) out [] [] := by
    rw [step.size,Nat.add_sub_cancel_left,Nat.sub_self]
    exact .endBlock rfl
  have read := Traced.command (by decide : 0 < 4) yes (show 0 < 4 by decide) action
    (Nat.le_of_eq step.size) done
  have ss : sites h i = [⟨n,n⟩] := by
    simp [sites,i,site,History.put,Split.link,pos]
  change Traced _ _ _ _ _ _ (Split.entry n 4 ++ []) (sites h i ++ []) at read
  rw [ss,List.append_nil,List.append_nil] at read
  have header := Uniform.triple_read false 0 legal (show One.tag n < Uniform.distanceSize false
    from allow.1)
  have pre : (coding e.large).accepts ({},One.code n 4)
      (Uniform.triple false 0 (One.q 4) (One.tag n)) := by rw [mode];exact header
  exact .last (.block (Split.coded_header (by decide : 0 < 4) (by decide) true)
    (.commands ⟨_,_,_,_,pre,read,rfl⟩))

theorem local_source (s : Standard) (d : Nat) {n : Nat} (pos : 0 < n) (room : n ≤ size 13) :
    Realized s d [localWire n] [localClient d n] := by
  let w := Window.mk 13 false
  let e := environment s.context ((files d).compile s) w
  let seed := List.replicate n (67 : UInt8)
  let h := History.put {} seed
  have len : seed.length = n := List.length_replicate
  have count : h.bytes.size = n := by simp [h,History.put,len]
  have bound : n ≤ 8176 := room
  have tag := smallRaw_read (by omega : 0 < seed.length) (by omega)
  have bytes : (alignedLiteral (w.wire.length+(smallRaw seed.length).length) seed.length).accepts
      seed (List.replicate (padding (w.wire.length+20)) false ++ Wire.unpack seed) :=
    ⟨rfl,by rw [raw_length]⟩
  have head : Piece e w.wire.length {} false h (rawBlock w.wire.length seed) []
      (some (smallRaw seed.length).length) := .block tag (.literals bytes)
  have step := Split.follow e h pos (by omega) (Nat.le_of_eq count.symm)
    room (by decide : 2 ≤ 4) (by decide)
  have tr := Tracked.more head
    (local_run (e := e) rfl (w.wire.length+(rawBlock w.wire.length seed).length) count step)
  let out := Split.grow h n 4
  let rep : Report := ⟨w,summary w.size d [⟨n,n⟩],(smallRaw seed.length).length⟩
  refine ⟨[⟨localWire n,rep,out.bytes.toList⟩],rfl,?_,List.forall_mem_singleton.mpr
    ⟨?_,by simp [rep,w,Window.Valid],_,_,_,_,tr,rfl,rfl,?_,rfl⟩⟩
  · simp only [Record.client,rep,localClient,Client.source,accumulate_eq,List.map_singleton]
    rfl
  · change out.bytes.toList.length ≤ n+4
    rw [Array.length_toList,show out.bytes.size = _ from step.size,count]
    exact Nat.le_refl _
  · rw [size_eq];rfl

end RCompress.Shared.Group.Real
