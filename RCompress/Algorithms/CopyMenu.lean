import RCompress.Algorithms.AliasBand

namespace RCompress.Brotli.Encode

def canSkip (xs : Bytes) (n : Nat) : Bool :=
  Wire.Band.find xs.length inserts < 8 && Wire.Band.find n copies < 16

def repeatPacket (xs : Bytes) (n : Nat) : Packet :=
  ⟨xs,n,true,some ⟨0,0⟩⟩

def ordinaryPacket (xs : Bytes) (n : Nat) (i : Index) : Packet :=
  ⟨xs,n,false,some i⟩

def copyMenu (mode : Config) (r : Recent) (xs : Bytes) (d n : Nat) :=
  (if d == r.last && canSkip xs n then [repeatPacket xs n] else []) ++
  (aliases mode r d).map (ordinaryPacket xs n)

def following (r : Recent) (part : Phrase) (q : Packet) : Recent :=
  match part, q.index with
  | .back _ d _, some i => r.record i.code d
  | _, _ => r

variable {w d n : Nat} {r t : Recent} {mode : Config} {q : Packet} {xs : Bytes}

theorem Spells.finish {p : Distances} {part : Phrase} (ok : Spells p r part q t) :
    t = following r part q := by cases ok <;> rfl

theorem copy_size (mode : Config) (r : Recent) (xs : Bytes) (d n : Nat) :
    (copyMenu mode r xs d n).length ≤ 6 := by
  have cap := four r d
  rw [copyMenu,List.length_append,List.length_map,aliases,List.length_append,
    List.length_map,List.length_singleton]
  split <;> simp only [List.length_singleton,List.length_nil] <;> omega

theorem copy_exact (width : legal w) (valid : Feasible w (.back xs d n)) :
    q ∈ copyMenu mode r xs d n ↔
      Spells mode.params r (.back xs d n) q (following r (.back xs d n) q) := by
  obtain ⟨pos,cap,low,total⟩ := valid
  rw [copyMenu,List.mem_append,List.mem_map]
  constructor
  · rintro (hidden|⟨i,allowed,rfl⟩)
    · split at hidden
      next can =>
        rw [Bool.and_eq_true] at can
        have eq := beq_iff_eq.mp can.1
        have index : Index.Valid ⟨0,0⟩ mode.params r d :=
          ⟨⟨Nat.lt_of_lt_of_le (by decide : 0 < 64) (extent mode).1,.inl rfl⟩,
            Nat.two_pow_pos _,eq.symm,pos⟩
        rw [List.mem_singleton.mp hidden]
        apply Spells.back _ index (fun _ => rfl)
        simp [Command.Valid]
        have small := can.2
        simp [canSkip] at small
        omega
      next => contradiction
    · exact .back (by simp [Command.Valid];omega) ((alias_iff width pos cap).mp allowed) (by simp)
  · intro ok
    generalize h : following r (.back xs d n) q = t at ok
    cases ok with
    | @back _ _ _ hide i cmd offered reuse =>
      cases hide with
      | false => exact .inr ⟨_,(alias_iff width pos cap).mpr offered,rfl⟩
      | true =>
        have eq := reuse rfl
        obtain ⟨_,x,y⟩ := Index.short offered (by omega)
        rw [eq] at y
        have same : d = r.last := y.symm
        have short := cmd.2.2.2 rfl
        have test : d == r.last && canSkip xs n := by simp [canSkip,same,short]
        have shape : i = ⟨0,0⟩ := by cases i;simp_all
        left
        rw [ite_eq_left test,shape]
        exact List.mem_cons_self ..

theorem six : (copyMenu {} ⟨4,4,4,4⟩ [] 4 3).length = 6 := by decide +kernel

end RCompress.Brotli.Encode
