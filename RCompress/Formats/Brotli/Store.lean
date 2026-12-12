import RCompress.Formats.Brotli.Stream

namespace RCompress.Brotli
open Wire

theorem accept_of_run {α : Type} {g : Grammar α} {x : α} {bs : Bits}
    (hit : g.run bs = some (x,[])) : g.accepts x bs := by
  obtain ⟨_,spec,rfl⟩ := (Grammar.run_iff ..).mp hit
  simpa using spec

def smallRaw (n : Nat) : Bits := [false,false,false] ++ low 16 (n-1) ++ [true]

theorem smallRaw_read {n : Nat} (pos : 0 < n) (limit : n ≤ 65536) :
    header.accepts ⟨false,.raw n⟩ (smallRaw n) := by
  apply accept_of_run
  have short (r : Bits) : readLow 2 (false :: false :: r) = some (0,r) := rfl
  have fit : n-1 < 2^(16+4*0) := by omega
  simp [smallRaw,header,details,short,readLow_emit fit,Nat.sub_add_cancel pos]

def stop : Bits := [true,true]

theorem stop_ok : header.accepts ⟨true,.done⟩ stop := accept_of_run rfl

def rawBlock (pos : Nat) (xs : Bytes) :=
  smallRaw xs.length ++ (List.replicate (padding (pos+20)) false ++ unpack xs)

theorem raw_valid {xs : Bytes} (e : Environment) (h : History) (pos : Nat)
    (nonempty : 0 < xs.length) (limit : xs.length ≤ 65536) :
    MetaBlock e pos h false (h.put xs) (rawBlock pos xs) := by
  refine .block (smallRaw_read nonempty limit) (.literals ?_)
  have len : (smallRaw xs.length).length = 20 := by simp [smallRaw]
  rw [len]
  exact ⟨rfl,rfl⟩

def rawBlocks (pos : Nat) (xs : Bytes) : Bits :=
  if xs = [] then stop
  else
    let payload := rawBlock pos (xs.take 65536)
    payload ++ rawBlocks (pos+payload.length) (xs.drop 65536)
termination_by xs.length
decreasing_by
  have : 0 < xs.length := List.length_pos_iff.mpr (by assumption)
  rw [List.length_drop]
  omega

theorem put_append (h : History) (xs ys : Bytes) : (h.put xs).put ys = h.put (xs ++ ys) := by
  simp [History.put]

theorem raw_blocks_valid (e : Environment) (pos : Nat) (h : History) (xs : Bytes) :
    Sequence e pos h (h.put xs) (rawBlocks pos xs) := by
  rw [rawBlocks]
  split
  next empty =>
    subst xs
    have eq : h.put [] = h := by simp [History.put]
    rw [eq]
    exact .last (.block stop_ok .empty)
  next ne =>
    have posLen := List.length_pos_iff.mpr ne
    have upper : (xs.take 65536).length ≤ 65536 := by rw [List.length_take]; omega
    have lower : 0 < (xs.take 65536).length := by rw [List.length_take]; omega
    have first := raw_valid e h pos lower upper
    have next := raw_blocks_valid e (pos + (rawBlock pos (xs.take 65536)).length)
      (h.put (xs.take 65536)) (xs.drop 65536)
    rw [put_append,List.take_append_drop] at next
    exact .more first next
termination_by xs.length
decreasing_by rw [List.length_drop]; omega

def store (xs : Bytes) := pack (false :: rawBlocks 1 xs)

theorem store_spec (ctx : ContextTables) (sources : Sources) (shared : Bool) (xs : Bytes) :
    Stream ctx sources shared (store xs) xs := by
  have w : (window shared).accepts ⟨16,false⟩ [false] := accept_of_run rfl
  exact ⟨_,_,_,_,w,raw_blocks_valid _ _ {} xs,by simp [History.put],unpack_pack _⟩

theorem store_roundtrip (s : Standard) {xs : Bytes} {limit : Nat} (ok : xs.length ≤ limit) :
    decompress s limit (store xs) = some xs :=
  decode_iff.mpr ⟨ok,store_spec ..⟩

end RCompress.Brotli
