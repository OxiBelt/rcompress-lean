import RCompress.Pipeline.BoundedCollect

namespace RCompress.Brotli.Micro.Capped
open Wire Rolling

def envelope : Node → Nat
  | .outer (.payload e _ _ (.coded _)) => Limit.ceiling e.large
  | _ => 223

def threshold (u : Node) := limit u - 1

theorem commandSize (p : Distances) :
    Limit.fullCommand p ≤ 223 ∧ Limit.referenceBits p ≤ 130 := by
  cases h : p.large <;> simp [Limit.fullCommand,Limit.referenceBits,Limit.extra,h]

theorem envelopeOK (u : Node) :
    limit u ≤ envelope u ∧ envelope u ≤ 2905154 := by
  cases u with
  | inner t b =>
    have := (commandSize t.tables.params).2
    simp only [limit,envelope];split <;> omega
  | outer s =>
    cases s with
    | start _ _ ext => cases ext <;> simp [limit,envelope]
    | head | done => simp [limit,envelope]
    | body _ _ _ c _ n =>
      have := (commandSize c.params).1
      simp only [limit,envelope];split <;> omega
    | payload e _ _ kind =>
      cases kind with
      | coded =>
        simp only [limit,envelope]
        cases e.large <;> simp [Limit.values.1,Limit.values.2]
      | _ => simp [limit,envelope]

variable {k q : Nat} {c d : Cursor k} {z : Sink k} {s : Option (Sink k)}
  {f : Bytes → Option Bytes}

theorem retain (ok : Below c) :
    c.suffix.length ≤ threshold c.node ∧ threshold c.node ≤ 2905153 := by
  obtain ⟨a,b⟩ := envelopeOK c.node
  unfold Below at ok;unfold threshold;omega

theorem join (ok : Below c) (input : Bytes) :
    (beginPacket c input).suffix.length ≤ threshold c.node + 8*input.length := by
  have := (retain ok).1
  simp only [beginPacket,post,List.length_append,unpack_length];omega

theorem space (ok : Good k s f) (parts : List Bytes) (pos : 0 < q)
    (hit : parts.foldl (receive q) s = some z) (xs : Bytes) :
    z.current.suffix.length < limit z.current.node ∧
      (beginPacket z.current xs).suffix.length ≤ 2905153 + 8*xs.length := by
  have result := ((packetized pos parts ok).bound z hit).2
  exact ⟨result, Nat.le_trans (join result xs) (Nat.add_le_add_right (retain result).2 _)⟩

theorem parked (fit : Space.Fits q c.node) (pos : 0 < q) (hit : poll q c = .parked d) :
    d.node.out.size < q ∧ Space.Fits q d.drain.node ∧ Below d.drain := by
  obtain ⟨eq,short⟩ := stops hit
  exact ⟨(Space.parked fit eq).2,Space.restart pos fit eq,(drain d).mpr short⟩

theorem next {data : Bundle} {after : Unit → Cursor k}
    (fit : Space.Fits q c.node) (pos : 0 < q) (hit : poll q c = .deliver data after) :
    data.first.size ≤ q ∧ Space.Fits q (after ()).node ∧ (after ()).node.out.size = 0 :=
  Space.ready pos fit (delivery hit)

end RCompress.Brotli.Micro.Capped
