import RCompress.Formats.Zstd.ScheduleRow

namespace RCompress.Zstd.Schedule
open Retention

def chunks (lib : Library) (src : Group.Source) (b : Nat) : Bytes → Nat → List Choice
  | xs,0 => [row lib src true xs]
  | xs,n+1 =>
    let part := xs.splitAt b
    row lib src false part.1 :: chunks lib src b part.2 n

def prepare (lib : Library) (src : Group.Source) (n : Nat) (xs : Bytes) :=
  let b := Group.width n
  chunks lib src b xs (Group.turns xs b)

def blocks (path : List Step) := path.map fun a => a.item.word ()

def render (path : List Step) := plainHeader.bytes ++ Group.body (blocks path)

def choose (rows : List Choice) := (solve rows none).trace rows none

def frame (lib : Library) (src : Group.Source) (n : Nat) (xs : Bytes) :=
  render (choose (prepare lib src n xs))

variable {lib : Library} {src : Group.Source} {xs : Bytes} {n b : Nat}
  {path : List Step} {old : Tracks}

theorem steps (small : b ≤ 131072) (fits : xs.length ≤ (n+1)*b)
    (ok : Walk (chunks lib src b xs n) old.tree path) (rule : WindowRule) (h : Bytes) :
    BlockStream 131072 (blocks path) (Group.body (blocks path)) ∧
      (Group.body (blocks path)).length = bill path ∧
      ∃ final, Decoded (Group.ctx rule) old h (blocks path) xs final := by
  induction n generalizing path old xs h with
  | zero =>
    simp only [Nat.zero_add,Nat.one_mul] at fits
    rw [chunks] at ok
    cases ok with
    | @step _ a _ _ tail origin rest =>
      cases rest
      obtain ⟨valid,last,price,action⟩ := row_ok (Nat.le_trans fits small) origin
      obtain ⟨t,done,_⟩ := action rule old h rfl
      simp only [blocks,Group.body,List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,bill_step,show bill ([] : List Step) = 0 from rfl,Nat.add_zero]
      exact ⟨.last (Block.shape_iff.mpr ⟨valid,rfl⟩) last,price,
        t,by simpa using Decoded.cons done (.nil _ _)⟩
  | succ n ih =>
    rw [chunks] at ok
    simp at ok
    cases ok with
    | @step _ a _ _ tail origin rest =>
      rw [Nat.succ_mul] at fits
      have next : (xs.drop b).length ≤ (n+1)*b := by rw [List.length_drop];omega
      have cap : (xs.take b).length ≤ 131072 := by rw [List.length_take];omega
      obtain ⟨valid,last,price,action⟩ := row_ok cap origin
      obtain ⟨t,done,same⟩ := action rule old h rfl
      rw [← same] at rest
      obtain ⟨wire,amount,u,run⟩ := ih next rest (h ++ xs.take b)
      have sound := Decoded.cons done run
      rw [List.take_append_drop] at sound
      refine ⟨.more (Block.shape_iff.mpr ⟨valid,rfl⟩) last wire,?_,_,sound⟩
      change ((a.item.word ()).bytes ++ Group.body (blocks tail)).length = _
      rw [List.length_append,price,amount,bill_step]

theorem realizes (ok : Walk (prepare lib src n xs) none path) (rule : WindowRule) :
    Stream (Group.profile rule) (render path) xs ∧ (render path).length = 6+bill path := by
  obtain ⟨wire,price,last,run⟩ :=
    steps (old := noTracks) (lib := lib) (src := src) (Nat.min_le_left ..)
      (Group.enough xs n) ok rule []
  have head : HeaderSpec ⟨131072,0,none,false⟩ plainHeader.bytes :=
    header_shape.mpr ⟨_,plain_header_valid,plain_header_meaning.symm,rfl⟩
  have shape := FrameSpec.standard head wire (checksum := none) (tr := []) (by rfl)
  rw [List.append_nil] at shape
  have sem := FrameOutput.standard (p := Group.profile rule) (h := ⟨131072,0,none,false⟩)
    (d := emptyDictionary) (cs := none) (by decide : 131072 ≤ httpMax) rfl run
    (.inl rfl) (.inl ⟨rfl,rfl⟩)
  constructor
  · refine ⟨List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le (by decide : 0 < 8) shape.progress),
      [.standard ⟨131072,0,none,false⟩ (blocks path) none],?_,?_⟩
    · simpa [render] using Series.cons shape Series.empty
    · simpa [render] using Joined.cons sem Joined.nil
  · rw [render,List.length_append,price,show plainHeader.bytes.length = 6 by decide +kernel]

theorem chosen_ok (rows : List Choice) : Walk rows none (choose rows) := (valid rows none).1

theorem exactSize (lib : Library) (src : Group.Source) (n : Nat) (xs : Bytes) :
    (frame lib src n xs).length = 6 + (solve (prepare lib src n xs) none).cost := by
  rw [frame,(realizes (chosen_ok _) .rfc).2,choose,(valid _ _).2.1]

theorem roundtrip (lib : Library) (src : Group.Source) (n : Nat) (rule : WindowRule)
    {k : Nat} (enough : xs.length ≤ k) :
    decode (Group.profile rule) k (frame lib src n xs) = some xs :=
  (decode_iff _ ..).mpr ⟨(realizes (chosen_ok _) rule).1,enough⟩

theorem optimum (rival : Walk (prepare lib src n xs) none path) :
    (frame lib src n xs).length ≤ (render path).length := by
  rw [exactSize,(realizes rival .rfc).2]
  exact Nat.add_le_add_left (optimal rival) _

end RCompress.Zstd.Schedule
