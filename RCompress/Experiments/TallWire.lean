import RCompress.Experiments.TallBook
import RCompress.Pipeline.PacketFold

namespace RCompress.Brotli.Limit.Peak
open Wire Encode

def library (m : Config) : Books :=
  ⟨twin 256 0,twin 704 8,twin m.params.alphabet 0⟩

def packet : Packet := ⟨[0],2,true,none⟩
def wire (m : Config) := Packed.write 16 m 1 (library m) [packet]

theorem alphabet (m : Config) : 0+1 < m.params.alphabet :=
  Nat.lt_of_lt_of_le (by decide : 1 < 64) (extent m).1

theorem describes (m : Config) : Sends m.params (library m) [packet] := by
  refine ⟨transmits (by decide : 0+1 < 256) ?_,transmits (by decide : 8+1 < 704) ?_,
    transmits (alphabet m) ?_⟩
  · change ∀ i ∈ [0], _
    simp
  · have head : packet.tag = 8 := by decide +kernel
    change ∀ i ∈ [packet.tag], _
    simp [head]
  · change ∀ i ∈ ([] : List Nat), _
    simp

theorem legal (m : Config) :
    Schedule m.params {} [.tail [0]] [packet] {} :=
  .cons (.tail (by unfold Command.Valid;decide : Command.Valid ⟨([0] : Bytes).length,2,true⟩)) (.nil _)

theorem accepted (m : Config) (ctx : ContextTables) (src : Sources) :
    decode ctx src false 1 (wire m) = some [0] := by
  rw [wire,Packed.equivalent _ _ (legal m) (describes m)]
  exact decode_iff.mpr ⟨by decide,stream (mode := m) (w := 16) (n := 2) ⟨by decide,by decide⟩
    (.literals (by decide : 0 < ([0] : Bytes).length)) (by decide) (legal m) (describes m) ctx src⟩

theorem lead (m : Config) :
    (preludeBits m (library m)).length = 5029+5*m.params.alphabet := by
  rw [preludeBits,library,List.length_append,List.length_append,List.length_append,controls_size]
  dsimp only
  rw [length (by decide : 0+1 < 256),length (by decide : 8+1 < 704),length (alphabet m)]
  unfold allowance;omega

theorem size (m : Config) :
    (wire m).length = (5059+5*m.params.alphabet)/8 := by
  have body : (data m.params (library m) [packet]).length = 2 := by
    have tag : packet.tag = 8 := by decide +kernel
    have payload : tailOf packet.command = [] := by decide +kernel
    have amount (n i : Nat) : ((twin n i).word i).length = 1 := by
      change (PrefixCode.word .shorterFirst (pair n i) i).length = 1
      rw [PrefixCode.book_size,left]
    have inserted (b : Write.Book) : Write.emit b packet.literals = b.word 0 := by
      change b.word 0 ++ [] = _;rw [List.append_nil]
    have dist : distBits m.params (library m) packet = [] := rfl
    simp only [data,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      Encode.wire,tagBits,tag,payload,inserted,dist,List.length_append]
    simp only [library,amount]
  rw [wire,Packed.equivalent _ _ (legal m) (describes m),emit,pack_length,block]
  simp only [List.length_append,lead,body,show (normal 16).wire.length = 1 from rfl,
    show (Uniform.finalHeader 1).length = 20 from rfl]
  congr 1;omega

theorem oneByte : (wire ⟨3,15⟩).length = 957 := by rw [size];decide

end RCompress.Brotli.Limit.Peak
