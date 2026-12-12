import RCompress.Formats.Zstd.GroupBlock

namespace RCompress.Zstd.Group

/-- Clip the requested block size to the interval 1 .. 128 KiB. -/
def width (requested : Nat) := min 131072 (max 1 requested)

def turns (xs : Bytes) (b : Nat) := (xs.length-1) / b

theorem enough (xs : Bytes) (n : Nat) : xs.length ≤ (turns xs (width n)+1)*width n := by
  have pos : 0 < width n := by unfold width;omega
  have lt := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self ((xs.length-1)/width n))
  rw [Nat.succ_eq_add_one] at lt
  unfold turns
  omega

/-- Feed forward the state of the winning block, including the no-update
    case when plain storage wins. -/
def plan (e : Engine) (b : Nat) (s : Tracks) (xs : Bytes) : Nat → List Block
  | 0 => [(pick e s xs true).1]
  | n+1 =>
    let first := pick e s (xs.take b) false
    first.1 :: plan e b first.2 (xs.drop b) n

def emit (e : Engine) (b : Nat) (s : Tracks) (xs : Bytes) (rev : List Block) : Nat → List Block
  | 0 => ((pick e s xs true).1 :: rev).reverse
  | n+1 =>
    let parts := xs.splitAt b
    let first := pick e s parts.1 false
    emit e b first.2 parts.2 (first.1 :: rev) n

def body (bs : List Block) : Bytes := bs.flatMap Block.bytes

variable {e f : Engine} {b n : Nat} {xs : Bytes}

theorem emit_spec (e : Engine) (b : Nat) (s : Tracks) (xs : Bytes) (rev : List Block) (n : Nat) :
    emit e b s xs rev n = rev.reverse ++ plan e b s xs n := by
  induction n generalizing s xs rev with
  | zero => simp [emit,plan]
  | succ n ih => simp [emit,plan,ih]

theorem plan_size (e : Engine) (b : Nat) (s : Tracks) (xs : Bytes) (n : Nat) :
    (plan e b s xs n).length = n+1 ∧ (body (plan e b s xs n)).length ≤ xs.length + 3*(n+1) := by
  induction n generalizing s xs with
  | zero =>
    have := pick_bound e s xs true
    simp [plan,body]
    omega
  | succ n ih =>
    obtain ⟨len,le⟩ := ih (pick e s (xs.take b) false).2 (xs.drop b)
    have bound := pick_bound e s (xs.take b) false
    rw [List.length_take] at bound
    rw [List.length_drop] at le
    simp only [body] at le
    simp only [plan,body,List.length_cons,len,List.flatMap_cons,List.length_append,true_and]
    omega

theorem plan_mono (cover : Covers e f) (small : b ≤ 131072)
    (fits : xs.length ≤ (n+1)*b) (s t : Tracks) :
    (body (plan e b s xs n)).length ≤ (body (plan f b t xs n)).length := by
  induction n generalizing xs s t with
  | zero =>
    simp only [Nat.zero_add,Nat.one_mul] at fits
    simpa [body,plan] using pick_mono cover s t xs true (by omega)
  | succ n ih =>
    rw [Nat.succ_mul] at fits
    have tail : (xs.drop b).length ≤ (n+1)*b := by rw [List.length_drop];omega
    simpa only [body,plan,List.flatMap_cons,List.length_append] using
      Nat.add_le_add (pick_mono cover s t (xs.take b) false (by rw [List.length_take];omega))
        (ih tail (pick e s (xs.take b) false).2 (pick f t (xs.take b) false).2)

theorem plan_ok (e : Engine) (rule : WindowRule) (small : b ≤ 131072)
    (fits : xs.length ≤ (n+1)*b) (s : Tracks) (h : Bytes) :
    let bs := plan e b s xs n
    BlockStream 131072 bs (body bs) ∧ ∃ final, Decoded (ctx rule) s h bs xs final := by
  induction n generalizing s h xs with
  | zero =>
    simp only [Nat.zero_add,Nat.one_mul] at fits
    obtain ⟨valid,last,done⟩ := pick_ok e s xs true (by omega) rule h
    simp only [plan,body,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    exact ⟨.last (Block.shape_iff.mpr ⟨valid,rfl⟩) last,_,by simpa using Decoded.cons done (.nil _ _)⟩
  | succ n ih =>
    rw [Nat.succ_mul] at fits
    have tail : (xs.drop b).length ≤ (n+1)*b := by rw [List.length_drop];omega
    obtain ⟨valid,last,done⟩ := pick_ok e s (xs.take b) false (by rw [List.length_take];omega) rule h
    obtain ⟨wire,t,rest⟩ := ih tail (pick e s (xs.take b) false).2 (h ++ xs.take b)
    have run := Decoded.cons done rest
    rw [List.take_append_drop] at run
    exact ⟨.more (Block.shape_iff.mpr ⟨valid,rfl⟩) last wire,t,run⟩

def blocks (e : Engine) (requested : Nat) (xs : Bytes) :=
  let b := width requested
  emit e b noTracks xs [] (turns xs b)

def frame (e : Engine) (requested : Nat) (xs : Bytes) :=
  plainHeader.bytes ++ body (blocks e requested xs)

theorem blocks_eq (e : Engine) (n : Nat) (xs : Bytes) :
    blocks e n xs = plan e (width n) noTracks xs (turns xs (width n)) := by
  simp [blocks,emit_spec]

theorem bound (e : Engine) (n : Nat) (xs : Bytes) :
    (frame e n xs).length ≤ 6 + xs.length + 3*(turns xs (width n)+1) := by
  have header : plainHeader.bytes.length = 6 := by decide +kernel
  rw [frame,List.length_append,header,blocks_eq]
  have := (plan_size e (width n) noTracks xs (turns xs (width n))).2
  omega

theorem frame_mono (cover : Covers e f) (n : Nat) (xs : Bytes) :
    (frame e n xs).length ≤ (frame f n xs).length := by
  rw [frame,frame,List.length_append,List.length_append,blocks_eq,blocks_eq]
  exact Nat.add_le_add_left (plan_mono cover (Nat.min_le_left ..) (enough xs n) _ _) _

def profile (rule : WindowRule) := {http with rule := rule}

theorem sound (e : Engine) (n : Nat) (xs : Bytes) (rule : WindowRule) :
    Stream (profile rule) (frame e n xs) xs := by
  obtain ⟨wire,last,run⟩ := plan_ok e rule (Nat.min_le_left ..) (enough xs n) noTracks []
  have head : HeaderSpec ⟨131072,0,none,false⟩ plainHeader.bytes :=
    header_shape.mpr ⟨_,plain_header_valid,plain_header_meaning.symm,rfl⟩
  have shape := FrameSpec.standard head wire (checksum := none) (tr := []) (by rfl)
  rw [List.append_nil] at shape
  have sem := FrameOutput.standard (p := profile rule) (h := ⟨131072,0,none,false⟩)
    (d := emptyDictionary) (cs := none) (by decide : 131072 ≤ httpMax) rfl run
    (.inl rfl) (.inl ⟨rfl,rfl⟩)
  rw [frame,blocks_eq]
  refine ⟨List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le (by decide : 0 < 8) shape.progress),
    [.standard ⟨131072,0,none,false⟩ (plan e (width n) noTracks xs (turns xs (width n))) none],?_,?_⟩
  · simpa [width] using Series.cons shape Series.empty
  · simpa [width] using Joined.cons sem Joined.nil

theorem roundtrip (e : Engine) (n : Nat) (rule : WindowRule) {k : Nat} (le : xs.length ≤ k) :
    decode (profile rule) k (frame e n xs) = some xs :=
  (decode_iff _ ..).mpr ⟨sound _ _ _ _,le⟩

theorem repricing (src : Source) (n : Nat) (xs : Bytes) :
    (frame (engine src true) n xs).length ≤ (frame (engine src false) n xs).length :=
  frame_mono (explicit_bound src true) n xs

theorem vs_plain (e : Engine) (xs : Bytes) (s : Tracks) :
    (body (plan e 131072 s xs (turns xs 131072))).length ≤ (encodeChunks xs).length := by
  have le (xs : Bytes) (last : Bool) :
      (pick e s xs last).1.bytes.length ≤ (selectBlock last xs).bytes.length := by
    rw [pick_size,Block.length]
    exact Nat.add_le_add_left (Nat.min_le_left ..) _
  rw [encodeChunks]
  split
  next small =>
    have zero : turns xs 131072 = 0 := Nat.div_eq_of_lt (by omega)
    rw [zero]
    simpa [body,plan] using le xs true
  next big =>
    have more : turns xs 131072 = turns (xs.drop 131072) 131072 + 1 := by
      unfold turns
      rw [Nat.div_eq_sub_div (by decide : 0 < 131072) (show 131072 ≤ xs.length-1 by omega),
        List.length_drop,show xs.length-1-131072 = xs.length-131072-1 by omega]
    rw [more]
    simpa only [body,plan,List.flatMap_cons,List.length_append] using
      Nat.add_le_add (le (xs.take 131072) false)
        (vs_plain e (xs.drop 131072) (pick e s (xs.take 131072) false).2)
termination_by xs.length
decreasing_by rw [List.length_drop];omega

theorem plain_bound (e : Engine) (xs : Bytes) :
    (frame e 131072 xs).length ≤ (encodePlain xs).length := by
  rw [frame,blocks_eq,encodePlain,List.length_append,List.length_append]
  exact Nat.add_le_add_left (vs_plain e xs noTracks) _

end RCompress.Zstd.Group
