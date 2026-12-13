import RCompress.Algorithms.Alternation
import RCompress.Spec.SendCheck
import RCompress.Reference.Scalar
import RCompress.Cost.UniformOptimum

namespace RCompress.Brotli.Encode.Surprise
open Wire PrefixCode Optimal

def seq : List Phrase := [.back (List.replicate 10 65) 4 2,.back [] 11 2]
def widths := [2,4,2,3,4] ++ List.replicate 12 0 ++ [2]
def library : Books :=
  ⟨Write.Book.singleton 256 65,
    ⟨low 2 1 ++ simpleBits 704 [128,256] false,fun i => [i == 256]⟩,
    ⟨low 41 259670675056,word .shorterFirst widths⟩⟩

def localPackets := nearest {} {} seq
def pushes : List Packet := [⟨List.replicate 10 65,2,false,some ⟨17,1⟩⟩,
  ⟨[],2,false,some ⟨2,0⟩⟩]

def rates : Rates := ⟨fun i => if i = 128 ∨ i = 256 then some 1 else none,
  fun i => Run.posted (width widths i)⟩

def localBits := emit 16 {} 14 library localPackets
def savedBits := emit 16 {} 14 library pushes

/-- Explicit tag zero wins the first decision in isolation by one
    bit. It then loses two bits on the next distance. -/
theorem immediate_cost :
    (options {} {} (.back (List.replicate 10 65) 4 2)).map (fare {} rates) =
      [some 5,some 6] ∧ localPackets.map (fare {} rates) = [some 5,some 5] ∧
      pushes.map (fare {} rates) = [some 6,some 3] := by decide +kernel

theorem gap : localBits.length = 16 ∧ savedBits.length = 15 := by decide +kernel
theorem best : Optimal.run {} rates {} seq = some ⟨9,pushes⟩ := by decide +kernel

def original : Plan := ⟨⟨library.literals,0⟩,⟨library.commands,2⟩,⟨library.distances,6⟩⟩
def forward := (refinePlan {} original seq).map (fun c => (c.packets,c.price 16 14))

theorem selected : forward = some (pushes,120) := by decide +kernel

def source := List.replicate 14 (65 : UInt8)
def first : Candidate := ⟨{},localPackets,original⟩
def updated : Plan := ⟨original.literals,original.commands,⟨library.distances,4⟩⟩
def optimalPacket : Candidate := ⟨{},pushes,updated⟩

theorem semantics : Meaning (limits 16 2) [] seq source := by
  let tokens := (List.replicate 10 (LZ.Token.lit 65)) ++ [.copy 4 2,.copy 11 2]
  have h : LZ.Expands (limits 16 2) [] tokens source := LZ.decode_iff.mp (by decide +kernel)
  exact converted h

theorem width : legal 16 := ⟨by decide,by decide⟩

theorem feasible : ∀ q ∈ seq, Feasible 16 q := eligible semantics (by decide +kernel)

theorem ends : first.Suitable seq ∧ optimalPacket.Suitable seq := by
  have a := (recentPolicy 16 {}).sound width {} seq feasible
  have b : Schedule (Config.params {}) {} seq pushes ⟨11,4,4,11⟩ := by
    have cmd (n : Nat) (lo : n ≤ 10) : Command.Valid ⟨n,2,false⟩ := by simp [Command.Valid];omega
    have first : Index.Valid ⟨17,1⟩ (Config.params {}) {} 4 := ⟨by decide,by decide,rfl,by decide⟩
    have second : Index.Valid ⟨2,0⟩ (Config.params {}) ⟨4,4,11,15⟩ 11 := ⟨by decide,by decide,rfl,by decide⟩
    exact .cons (.back (cmd _ (by decide)) first (by simp))
      (.cons (.back (cmd _ (by decide)) second (by simp)) (.nil _))
  exact ⟨⟨a,checked_iff.mp (by decide +kernel),checked_iff.mp (by decide +kernel),
      checked_iff.mp (by decide +kernel)⟩,
    ⟨⟨_,b⟩,checked_iff.mp (by decide +kernel),checked_iff.mp (by decide +kernel),
      checked_iff.mp (by decide +kernel)⟩⟩

theorem streams (ctx : ContextTables) (dicts : Sources) :
    Stream ctx dicts false localBits source ∧ Stream ctx dicts false savedBits source :=
  ⟨stream width semantics (by decide) (ends.1.1.choose_spec) ends.1.2.sends ctx dicts,
    stream width semantics (by decide) (ends.2.1.choose_spec) ends.2.2.sends ctx dicts⟩

theorem minimum (rival : Candidate) (ok : rival.Suitable seq) (mode : rival.mode = {})
    (same : key rival.books = key original) : 15 ≤ (rival.put 16 14).length := by
  obtain ⟨out,hit,_,_,_,_,best⟩ := optimize width feasible ends.1
  have chosen := selected
  change refinePlan {} original seq = some out at hit
  rw [forward,hit,Option.map_some] at chosen
  have amount := (Prod.mk.inj (Option.some.inj chosen)).2
  have le := (bits_le (best rival ok mode same) 16 14).1
  rw [Encode.size _ _ ok,Candidate.bytes]
  omega

end RCompress.Brotli.Encode.Surprise
