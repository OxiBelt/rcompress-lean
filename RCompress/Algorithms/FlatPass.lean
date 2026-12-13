import RCompress.Pipeline.InsertPack
import RCompress.Formats.Brotli.Choose

namespace RCompress.Brotli.Write.Flat
open Wire

structure Info where
  count : Nat := 0
  largest : Nat := 0
  deriving Repr, BEq, Inhabited

def scan (acc : Info) (x : UInt8) : Info := ⟨acc.count+1,max acc.largest x.toNat⟩
def inspect (xs : Bytes) := xs.foldl scan {}

def Info.width (s : Info) :=
  let d := s.largest.log2+1
  if d = 7 ∧ s.count < 4 then 8 else d

def Info.price (s : Info) := (overhead s.count + bits s.width s.count + 8)/8

def run (xs : Bytes) := packed (atDepth (inspect xs).width) xs

/-- Estimate the exact price first, then emit only the selected form. -/
def storedOrFlat (xs : Bytes) : Bytes :=
  let s := inspect xs
  if 0 < s.count ∧ s.count ≤ 16777216 ∧ s.price < storedSize s.count then
    packed (atDepth s.width) xs
  else directStore xs

theorem scan_info (acc : Info) (xs : Bytes) :
    (xs.foldl scan acc).count = acc.count + xs.length ∧
    ∀ n, (xs.foldl scan acc).largest ≤ n ↔ acc.largest ≤ n ∧ ∀ i ∈ symbols xs, i ≤ n := by
  induction xs generalizing acc with
  | nil => simp [symbols]
  | cons x xs ih =>
    obtain ⟨size,limit⟩ := ih (scan acc x)
    rw [List.foldl_cons,size]
    constructor
    · simp [scan,Nat.add_comm,Nat.add_left_comm]
    · intro n
      rw [limit]
      simp [scan,symbols,Nat.max_le,and_assoc]

theorem observed (xs : Bytes) :
    (inspect xs).count = xs.length ∧ (inspect xs).largest = (symbols xs).max?.getD 0 := by
  obtain ⟨size,high⟩ := scan_info {} xs
  refine ⟨by simpa [inspect] using size,?_⟩
  cases hit : (symbols xs).max? with
  | none =>
    have empty := List.max?_eq_none_iff.mp hit
    exact Nat.eq_zero_of_le_zero ((high 0).mpr ⟨Nat.zero_le _,by simp [empty]⟩)
  | some v =>
    obtain ⟨mem,top⟩ := List.max?_eq_some_iff.mp hit
    exact Nat.le_antisymm ((high _).mpr ⟨Nat.zero_le _,top⟩)
      (((high _).mp (Nat.le_refl _)).2 _ mem)

theorem width_eq (xs : Bytes) : (inspect xs).width = depth (symbols xs) := by
  rw [Info.width,depth,need,(observed xs).1,(observed xs).2,show (symbols xs).length = xs.length
    from List.length_map _]

theorem run_eq (xs : Bytes) : run xs = encode xs := by
  rw [run,width_eq]
  exact packed_eq (offered xs)

theorem run_size (xs : Bytes) : (run xs).length = (inspect xs).price := by
  rw [run_eq,encode,wire_size,choose,charge (valid (byte_bound xs)),Info.price,width_eq,(observed xs).1]

theorem choose_ok (ctx : ContextTables) (src : Sources) (xs : Bytes) :
    Stream ctx src false (storedOrFlat xs) xs ∧
    (storedOrFlat xs).length ≤ storedSize xs.length ∧
    (fits xs → (storedOrFlat xs).length = min (run xs).length (storedSize xs.length)) := by
  have compressed := run_size xs
  rw [storedOrFlat]
  split
  next chosen =>
    rw [(observed xs).1] at chosen
    change Stream ctx src false (run xs) xs ∧ (run xs).length ≤ _ ∧
      (fits xs → (run xs).length = _)
    have parsed := full (xs := xs) ⟨chosen.1,chosen.2.1⟩ ctx src
    rw [← run_eq] at parsed
    exact ⟨parsed,by omega,by intro;omega⟩
  next raw =>
    rw [(observed xs).1] at raw
    refine ⟨by rw [directStore_eq];apply store_spec,by rw [direct_size];exact Nat.le_refl _,?_⟩
    intro allowed
    rw [direct_size]
    unfold fits at allowed
    omega

end RCompress.Brotli.Write.Flat
