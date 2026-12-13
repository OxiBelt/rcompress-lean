import RCompress.Formats.Zstd.FSE.LiveScan
import RCompress.Core.Tail

namespace RCompress.Zstd.FSE.Compact
open Wire

variable {mass slots start logMax : Nat} {ps : Distribution} {word : Bits}
  {xs tail : Bytes} {t : Table}

theorem read (ok : Counts mass ps word) (fits : ps.length ≤ slots) (start : Nat)
    (rev : Entries) (rest : Bits) :
    scan mass start rev slots (word++rest) =
      some (rev.reverse ++ entries start ps,rest) := by
  induction ok generalizing start rev slots with
  | done => simp [scan,entries]
  | @nonzero n x a b ps pos active head _ ih =>
    rw [List.length_cons] at fits
    have got := (getBound_exact (Nat.zero_lt_succ n) (a++(b++rest)) x (b++rest)).mpr
      ⟨a,head,rfl⟩
    have used := (frequency_bound _ _ pos head.1 active).1
    have nz : frequency x ≠ 0 := by intro e;rw [e] at used;contradiction
    rw [scan,ite_eq_right (Nat.ne_of_gt pos),ite_eq_right (by omega : slots ≠ 0),
      List.append_assoc,got]
    simp only [Option.bind_eq_bind,Option.bind_some,active,↓reduceIte]
    rw [ih (slots := slots-1) (by omega),
      List.reverse_cons,List.append_assoc,entries,ite_eq_right nz]
    rfl
  | @skip n z a b c ps pos head zeros _ ih =>
    rw [List.length_append,List.length_replicate] at fits
    have got := (getBound_exact (Nat.zero_lt_succ n) (a++(b++(c++rest))) 1 (b++(c++rest))).mpr
      ⟨a,head,rfl⟩
    rw [scan,ite_eq_right (Nat.ne_of_gt pos),ite_eq_right (by omega : slots ≠ 0),
      List.append_assoc,List.append_assoc,got]
    simp only [Option.bind_eq_bind,Option.bind_some,↓reduceIte,skip_zero,zeros.read (by omega : z < slots),
      show z < slots by omega]
    rw [ih (slots := slots-(z+1)) (by omega),gaps]

def applyTable (make : Nat → Entries → Table) (logMax slots : Nat) (xs : Bytes) : Option (Table × Bytes) := do
  let (tag,r) ← readLow 4 (unpack xs)
  let log := tag+5
  if log ≤ logMax then
    let (rows,bits) ← scan (2^log) 0 [] slots r
    if 2 ≤ rows.length then some (make log rows,byteTail bits) else none
  else none

def parse := applyTable table

theorem activeCount (ps : Distribution) : (entries 0 ps).length = (ps.filter (· != 0)).length := by
  have eq := congrArg List.length (values ps 0)
  rw [List.length_map] at eq;exact eq

theorem scan_eq (slots mass : Nat) (bs : Bits) :
    scan mass 0 [] slots bs = (getCounts slots mass bs).map (fun (ps,r) => (entries 0 ps,r)) := by
  cases dense : getCounts slots mass bs with
  | none =>
    cases sparse : scan mass 0 [] slots bs with
    | none => rfl
    | some pair =>
      obtain ⟨rows,r⟩ := pair
      obtain ⟨_,_,small,ok,rfl,_⟩ := sound sparse
      rw [ok.read small] at dense;contradiction
  | some pair =>
    obtain ⟨ps,r⟩ := pair
    obtain ⟨enough,word,valid,rfl⟩ := counts_sound dense
    exact read valid enough 0 [] r

theorem parse_eq (logMax slots : Nat) (xs : Bytes) :
    parse logMax slots xs = (readDescription logMax slots xs).map
      (fun (d,r) => (build d.log d.weights,r)) := by
  rw [parse,applyTable,readDescription]
  cases readLow 4 (unpack xs) with
  | none => rfl
  | some pair =>
    obtain ⟨v,r⟩ := pair
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    split
    next =>
      rw [scan_eq]
      cases got : getCounts slots (2^(v+5)) r with
      | none => rfl
      | some pair =>
        obtain ⟨ps,bits⟩ := pair
        obtain ⟨_,_,ok,_⟩ := counts_sound got
        simp only [Option.map_some,Option.bind_some,activeCount,multiple,builds (by omega) ok.fits]
        split <;> rfl
    next => rfl

end RCompress.Zstd.FSE.Compact
