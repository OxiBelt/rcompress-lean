import RCompress.Algorithms.Waves.WaveWindow

namespace RCompress.LZ.Wave.Local.Roll

variable {menu : List Mode} {f : Fee} {xs : List Op} {h v : Bytes} {i j t x y : Nat}

theorem existsPrice (run : execute h xs = some v) (live : ∃ m ∈ menu, 0 < m.width)
    (le : t ≤ xs.length) (f : Fee) : ∃ x, value menu f xs t = some x := by
  obtain ⟨m,mem,pos⟩ := live
  obtain ⟨ts,valid⟩ := DP.feasible run mem pos le
  obtain ⟨p,yes,_⟩ := (DP.certified menu f le (Nat.le_refl _)).covers ts valid
  exact ⟨p.cost,by rw [value,yes];rfl⟩

theorem ascending (bound : j ≤ xs.length) (order : i ≤ j)
    (early : value menu f xs i = some x) (late : value menu f xs j = some y) :
    x ≤ y := by
  obtain ⟨p,atI,rfl⟩ := Option.map_eq_some_iff.mp early
  obtain ⟨q,atJ,rfl⟩ := Option.map_eq_some_iff.mp late
  have one := DP.certified menu f (Nat.le_trans order bound) (Nat.le_refl _)
  have two := DP.certified menu f bound (Nat.le_refl _)
  rw [atI] at one
  rw [atJ] at two
  exact DP.monotone order one two

/-- Compare a valid predecessor to the price immediately before
    issuing this byte. The necessary interval depends on this
    particular mode, not on the age or absolute stream length. -/
theorem spread {m : Mode} (mem : m ∈ menu) (ok : t+1 ≤ xs.length)
    (live : earliest xs m (t+1) ≤ t)
    (before : value menu f xs (earliest xs m (t+1)) = some x)
    (current : value menu f xs t = some y) :
    x ≤ y ∧ y ≤ x+f m := by
  have cap : t ≤ xs.length := by omega
  refine ⟨ascending cap live before current,?_⟩
  obtain ⟨p,atL,rfl⟩ := Option.map_eq_some_iff.mp before
  have start := DP.certified menu f (Nat.le_trans live cap) (Nat.le_refl _)
  have valid := start.valid _ atL
  have joined := finishAt valid.live mem ok (Nat.le_refl _) (Nat.lt_succ_of_le live)
  have cert := DP.certified menu f ok (Nat.le_refl _)
  obtain ⟨q,hit,le⟩ := cert.covers _ joined
  have endAt : value menu f xs (t+1) = some q.cost := by rw [value,hit];rfl
  have step := ascending ok (Nat.le_succ _) current endAt
  rw [appended,← valid.sum] at le
  exact Nat.le_trans step le

end RCompress.LZ.Wave.Local.Roll

namespace RCompress.LZ.Wave.Local.Roll

def difference (modulo recent older : Nat) := (modulo-older+recent)%modulo

theorem subtract {a b m : Nat} (order : a ≤ b) (fits : b-a < m) :
    difference m (b%m) (a%m) = b-a := by
  have pos : 0 < m := by omega
  have low := Nat.mod_lt a pos
  rw [difference,Nat.add_mod_mod]
  have shift : (m-a%m+b)%m = (m-a%m+(a%m+(b-a)))%m := by
    rw [← Nat.add_assoc]
    have eq : m-a%m+b = m-a%m+a+(b-a) := by omega
    rw [eq,← Nat.mod_add_mod (m-a%m+a) m (b-a),← Nat.mod_add_mod (m-a%m+a%m) m (b-a),
      Nat.add_mod_mod]
  rw [shift,← Nat.add_assoc,Nat.sub_add_cancel (Nat.le_of_lt low),
    Nat.add_mod_left,Nat.mod_eq_of_lt fits]

/-- Wrapping word subtraction recovers the true nonnegative discount. -/
theorem word {a b w : Nat} (order : a ≤ b) (fits : b-a < 2^w) :
    (BitVec.ofNat w b - BitVec.ofNat w a).toNat = b-a := by
  rw [BitVec.toNat_sub,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  exact subtract order fits

theorem carry {x y w : Nat} (le : x ≤ y) :
    BitVec.ofNat w x + BitVec.ofNat w (y-x) = BitVec.ofNat w y := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.add_mod_mod,Nat.mod_add_mod,Nat.add_sub_cancel' le]

theorem needed {n m : Nat} (pos : 0 < m) :
    (∀ a b, a ≤ b → b-a ≤ n → difference m (b%m) (a%m) = b-a) ↔ n < m := by
  constructor
  · intro all
    by_cases small : m ≤ n
    · have hit := all 0 m (Nat.zero_le _) small
      simp [difference] at hit
      omega
    · omega
  · exact fun h _ _ le fit => subtract le (Nat.lt_of_le_of_lt fit h)

end RCompress.LZ.Wave.Local.Roll

namespace RCompress.LZ.Wave.Local.Roll

variable {menu : List Mode} {f : Fee} {xs : List Op} {h v : Bytes} {t w : Nat}

def price (menu : List Mode) (f : Fee) (xs : List Op) (i : Nat) :=
  (value menu f xs i).getD 0

def supported (menu : List Mode) := ∃ m ∈ menu, 0 < m.width
def small (menu : List Mode) (f : Fee) (w : Nat) := ∀ m ∈ menu, 0 < m.width → f m < 2^w

theorem valid (run : execute h xs = some v) (live : supported menu) (f : Fee)
    (fit : t ≤ xs.length) : value menu f xs t = some (price menu f xs t) := by
  obtain ⟨x,h⟩ := existsPrice run live fit f
  rw [price,h];rfl

def adjusted (f : Fee) (base : BitVec w) (get : Nat → BitVec w) (a : Mode × Nat) : Option Nat :=
  if a.2 = 0 then none else some (f a.1 - (base-get a.2).toNat)

theorem offset (run : execute h xs = some v) (live : supported menu)
    (fit : t+1 ≤ xs.length) (wordSize : small menu f w)
    (get : Nat → BitVec w) (p : Mode × Nat) (mem : p ∈ windows menu xs (t+1))
    (saved : p.2 ≠ 0 → get p.2 = BitVec.ofNat w (price menu f xs (t+1-p.2))) :
    (adjusted f (BitVec.ofNat w (price menu f xs t)) get p).map (price menu f xs t + ·) =
      raw f (fun age => value menu f xs (t+1-age)) p := by
  obtain ⟨m,yes,rfl⟩ := List.mem_map.mp mem
  simp only [adjusted,raw] at saved ⊢
  split
  · rfl
  next used =>
    have ⟨len,cap⟩ := fits xs m (t+1)
    have le : earliest xs m (t+1) ≤ t := by unfold reach at used;omega
    have old := valid run live f (Nat.le_trans le (by omega : t ≤ xs.length))
    have here := valid run live f (by omega : t ≤ xs.length)
    obtain ⟨lower,upper⟩ := spread yes fit le old here
    have size := wordSize m yes (by omega)
    rw [saved used,restore,word lower (by omega),old,Option.map_some,Option.map_some,Option.some.injEq]
    omega

end RCompress.LZ.Wave.Local.Roll

namespace RCompress.LZ.Wave.Local.Roll

/-- The second literal can extend the first issue for free. With a
    two-bit word, however, the price four looks like zero. -/
theorem wrapExample :
    let ops := WidthExample.ops
    let menu := [WidthExample.mode]
    let f : Fee := fun _ => 4
    value menu f ops 0 = some 0 ∧ value menu f ops 1 = some 4 ∧
    value menu f ops 2 = some 4 ∧ reach ops WidthExample.mode 2 = 2 ∧
    adjusted f (BitVec.ofNat 2 4) (fun _ => 0) (WidthExample.mode,2) = some 4 ∧
    adjusted f (BitVec.ofNat 3 4) (fun _ => 0) (WidthExample.mode,2) = some 0 := by
  decide +kernel

end RCompress.LZ.Wave.Local.Roll
