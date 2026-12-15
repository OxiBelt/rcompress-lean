import RCompress.Algorithms.Waves.ModePruning

namespace RCompress.LZ.Wave.Local.Skip
open Roll

def Sorted (f : Fee) (ms : List Mode) := ms.Pairwise (fun a b => f a ≤ f b)

def sorted (f : Fee) : List Mode → Bool
  | [] | [_] => true
  | a::b::xs => decide (f a ≤ f b) && sorted f (b::xs)

theorem sorted_iff (f : Fee) (ms : List Mode) : sorted f ms ↔ Sorted f ms := by
  induction ms with
  | nil => exact ⟨fun _ => .nil,fun _ => rfl⟩
  | cons a ms ih =>
    cases ms with
    | nil => simp [Sorted,sorted]
    | cons b xs =>
      rw [sorted,Bool.and_eq_true,decide_eq_true_eq,ih]
      conv => rhs;rw [Sorted,List.pairwise_cons]
      constructor
      · rintro ⟨le,h⟩
        obtain ⟨first,more⟩ := List.pairwise_cons.mp h
        exact ⟨List.forall_mem_cons.mpr ⟨le,fun c mem => Nat.le_trans le (first c mem)⟩,h⟩
      · exact fun h => ⟨h.1 b List.mem_cons_self,h.2⟩

variable {menu : List Mode} {f : Fee} {xs : List Op} {h v : Bytes} {t w : Nat}
    {q : Register w}

theorem order (fees : Sorted f menu) (xs : List Op) (e : Nat) :
    ordered f (windows menu xs e) := by
  rw [ordered,windows,List.pairwise_map]
  exact fees

theorem comparable (run : execute h xs = some v) (live : supported menu)
    (fit : t+1 ≤ xs.length) (width : small menu f w) (prior : q.Holds menu f xs t) :
    Valid f (windows menu xs (t+1)) (adjusted f q.current (q.cache.read 0)) := by
  have exact (a : Item) (mem : a ∈ windows menu xs (t+1)) (yes : 0 < a.2) :
      ∃ x, adjusted f q.current (q.cache.read 0) a = some x ∧
        price menu f xs t+x = price menu f xs (t+1-a.2)+f a.1 := by
    obtain ⟨m,yesM,orig⟩ := List.mem_map.mp mem
    subst a
    have ⟨limit,inWidth⟩ := fits xs m (t+1)
    have exact := offset run live fit width (q.cache.read 0) (m,reach xs m (t+1))
      (List.mem_map.mpr ⟨_,yesM,rfl⟩)
    have found := exact (fun ne => by
      have cap := Nat.le_trans inWidth (contains menu m yesM).1
      rw [prior.1.fetch _ yes cap limit]
      simp only
      rw [show t+1+1-reach xs m (t+1)-1 = t+1-reach xs m (t+1) by omega])
    have pre := valid run live f (t := t+1-reach xs m (t+1)) (by omega)
    rw [← prior.2,Roll.raw,ite_eq_right (Nat.ne_of_gt yes),pre,Option.map_some,
      Option.map_eq_some_iff] at found
    exact found
  intro a mem x hit
  have pos : 0 < a.2 := by
    rw [adjusted] at hit
    split at hit
    · contradiction
    · omega
  obtain ⟨_,same,eq⟩ := exact a mem pos
  rw [hit] at same
  cases same
  refine ⟨pos,?_⟩
  intro b hb fee reach
  obtain ⟨y,issued,cost⟩ := exact b hb (Nat.lt_of_lt_of_le pos reach)
  have previous := ascending (by omega : t+1-a.2 ≤ xs.length)
    (by omega : t+1-b.2 ≤ t+1-a.2)
    (valid run live f (by omega)) (valid run live f (by omega))
  unfold cheaper at fee
  exact ⟨y,issued,by omega⟩

end RCompress.LZ.Wave.Local.Skip

namespace RCompress.LZ.Wave.Local.Skip
open Roll

def select (ok : Bool) (ages : Ages) := if ok then keep 0 ages else ages

def fast (w : Nat) (menu : List Mode) (f : Fee) (xs : List Op) :=
  let test := sorted f menu
  let cap := widest menu
  paired cap (depth cap) menu (Register.begin w cap,0)
    (fun data ages => Register.sumStep f data (select test ages)) xs

def estimate (menu : List Mode) (f : Fee) (xs : List Op) :=
  if xs.isEmpty || menu.any (fun m => decide (0 < m.width)) then
    some (fast (Register.bits f menu) menu f xs).2.2
  else none

variable {menu : List Mode} {f : Fee} {xs : List Op} {h v : Bytes} {t w : Nat}
    {q : Register w}

theorem delta (run : execute h xs = some v) (live : supported menu)
    (fit : t+1 ≤ xs.length) (width : small menu f w) (prior : q.Holds menu f xs t) :
    q.delta f (select (sorted f menu) (windows menu xs (t+1))) =
      q.delta f (windows menu xs (t+1)) := by
  rw [select]
  split
  next yes =>
    have exact := preserve (order ((sorted_iff ..).mp yes) xs (t+1)) _
      (comparable run live fit width prior)
    exact congrArg (fun q => q.getD 0) exact
  next => rfl

theorem equivalent (run : execute h xs = some v) (live : supported menu)
    (width : small menu f w) (fit : t ≤ xs.length) :
    fast w menu f (xs.take t) = Register.run w menu f (xs.take t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have input : t < xs.length := fit
    have eq := ih (by omega)
    obtain ⟨old,prior,_⟩ := Register.prefixState run live width (by omega : t ≤ xs.length)
    have here := progress run (contains menu) old (List.getElem?_eq_getElem input)
    rw [List.take_succ_eq_append_getElem input]
    simp only [fast,Register.run,paired,List.foldl_append,List.foldl_cons,List.foldl_nil] at eq ⊢
    rw [eq]
    simp only [Register.run,paired] at prior here
    simp only [combine,Register.sumStep,here.reaches,delta run live fit width prior]

theorem price_eq (run : execute h xs = some v) (menu : List Mode) (f : Fee) :
    estimate menu f xs = (DP.solve menu f xs).map DP.Path.cost := by
  rw [← Register.exact run,estimate,Register.estimate]
  split
  next yes =>
    rcases Bool.or_eq_true_iff.mp yes with short|yes
    · obtain rfl := List.isEmpty_iff.mp short
      rfl
    · have live : supported menu := by simpa only [supported,List.any_eq_true,decide_eq_true_eq] using yes
      have eq := equivalent run live ((Register.selected menu f _).mp (Nat.le_refl _)) (Nat.le_refl _)
      rw [List.take_length] at eq
      rw [eq]
  next => rfl

end RCompress.LZ.Wave.Local.Skip

namespace RCompress.LZ.Wave.Local.Skip

def queries (xs : Ages) := xs.countP (fun x => decide (0 < x.2))

theorem reduced (xs : Ages) : queries (keep 0 xs) = (keep 0 xs).length ∧
    (keep 0 xs).length ≤ queries xs := by
  have live : queries (keep 0 xs) = (keep 0 xs).length :=
    List.countP_eq_length.mpr fun _ h => decide_eq_true (record h)
  refine ⟨live,?_⟩
  rw [← live,queries,queries]
  exact (sub xs 0).countP_le

theorem breakEven (n price one extra : Nat) (before after : Nat)
    (le : after ≤ before) :
    n*one + extra + after*price < before*price ↔
      n*one + extra < (before-after)*price := by
  have enough := Nat.mul_le_mul_right price le
  rw [Nat.sub_mul];omega

end RCompress.LZ.Wave.Local.Skip
