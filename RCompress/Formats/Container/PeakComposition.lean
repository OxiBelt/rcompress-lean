import RCompress.Formats.Container.PeakSummary
import RCompress.Formats.Container.PlacementPlanner
import RCompress.Experiments.Container

namespace RCompress.Container.Placement.Joint
open RCompress.Container.Stream RCompress.Container.Stream.Pressure

/-- Ignore control components whose updates cannot change the header
    ledger of an extended frame. -/
def balance (r : Reader) (q : Debt) : List Located → Nat
  | [] => q.volume
  | a::xs => max (q.volume+r.pay a.chunk) (balance r (q.step a) xs)

theorem start (r : Reader) (q : Debt) (xs : List Located) :
    q.volume ≤ balance r q xs := by
  cases xs with
  | nil => exact Nat.le_refl _
  | cons => rw [balance];omega

theorem extended (r : Reader) (p : Profile) (k : ProfileOrder.Code true)
    (t : Tail) (q : Debt) (xs : List Located) :
    bill r p (.extended k t q) xs = balance r q xs := by
  induction xs generalizing k t q with
  | nil => rfl
  | cons a xs ih =>
    rw [bill,balance,LayoutState.step,ih]
    rfl

def accumulate (a : Located) (rev : List Entry) := a.entry.toList ++ rev

theorem grow {a : Located} (plain : a.directory = none) (rev : List Entry) :
    Debt.step (.prior rev) a = .prior (accumulate a rev) ∧
    Debt.bytes (accumulate a rev) = Debt.bytes rev+Trade.weight a := by
  rw [Debt.step,accumulate,Trade.weight]
  cases a.entry with
  | none => rw [plain];exact ⟨rfl,rfl⟩
  | some e => exact ⟨rfl,Nat.add_comm ..⟩

theorem tag (xs : List Located) (a : Located) (rev : List Entry) :
    ((a::xs).filterMap Located.entry).reverse++rev =
      (xs.filterMap Located.entry).reverse ++ accumulate a rev := by
  rw [List.filterMap_cons,accumulate]
  cases a.entry <;> simp

theorem leading (r : Reader) (xs rest : List Located) (rev : List Entry)
    (plain : xs.filterMap Located.directory = []) :
    balance r (.prior rev) (xs++rest) =
      max (Debt.bytes rev+(tally r xs).past)
        (balance r (.prior ((xs.filterMap Located.entry).reverse++rev)) rest) := by
  induction xs generalizing rev with
  | nil => exact (Nat.max_eq_right (start r (.prior rev) rest)).symm
  | cons a xs ih =>
    obtain ⟨no,more⟩ := Small.separate plain
    obtain ⟨eq,amount⟩ := grow no rev
    rw [List.cons_append,balance,eq,ih _ more,amount,pastCons,tag]
    change max (Debt.bytes rev+_) _ = _
    omega

end RCompress.Container.Placement.Joint

namespace RCompress.Container.Placement.Joint
open RCompress.Container.Stream RCompress.Container.Stream.Pressure

theorem paid {a : Located} (plain : a.directory = none) (xs : List Located)
    (p e : Nat) (after : List Entry) :
    Debt.step (.due p e (((a::xs).filterMap Located.entry)++after)) a =
      .due p e ((xs.filterMap Located.entry)++after) := by
  rw [List.filterMap_cons,Debt.step]
  cases a.entry with
  | none => rw [plain]
  | some x =>
    let bs := xs.filterMap Located.entry
    have eq : removeFront [x] ((x::bs)++after) = some (bs++after) := removeFront_iff.mpr rfl
    change Debt.reconcile p e (removeFront [x] ((x::bs)++after)) = _
    rw [eq];rfl

theorem mass (p e : Nat) (xs : List Located) (after : List Entry) :
    (Debt.due p e (xs.filterMap Located.entry ++ after)).volume =
      Trade.mass xs + Debt.bytes after := by
  simp [Debt.volume,Debt.live,Debt.bytes,Trade.mass,Debt.Budget.weight]

theorem trailing (r : Reader) (xs rest : List Located) (p e : Nat) (after : List Entry)
    (plain : xs.filterMap Located.directory = []) :
    balance r (.due p e (xs.filterMap Located.entry++after)) (xs++rest) =
      max ((tally r xs).future+Debt.bytes after) (balance r (.due p e after) rest) := by
  induction xs with
  | nil =>
    have h := start r (.due p e after) rest
    change _ = max (0+Debt.bytes after) (balance r (.due p e after) rest)
    rw [Nat.zero_add]
    exact (Nat.max_eq_right h).symm
  | cons a xs ih =>
    obtain ⟨no,more⟩ := Small.separate plain
    rw [List.cons_append,balance,mass,paid no,ih more,futureCons]
    omega

theorem switch (a : Located) {p : Nat} {d : Directory} (found : a.directory = some (p,d))
    (prior due : List Entry) (exact : d.entries = prior++due) :
    Debt.step (.prior prior.reverse) a = .due p d.repeated due := by
  have clear : a.entry = none := by
    rw [Located.directory] at found
    rw [Located.entry]
    cases eq : a.chunk.value <;> rw [eq] at found <;> first | rfl | contradiction
  have hit : removeFront prior d.entries = some due := removeFront_iff.mpr exact
  rw [Debt.step,clear,found]
  change Debt.reconcile p d.repeated (removeFront prior.reverse.reverse d.entries) = _
  rw [List.reverse_reverse,hit];rfl

end RCompress.Container.Placement.Joint

namespace RCompress.Container.Placement.Joint
open RCompress.Container.Stream RCompress.Container.Stream.Pressure

def price (x y : Span) (directory footer : Nat) :=
  max (max x.past (x.mass+directory)) (max y.future footer)

theorem combine (r : Reader) (xs ys : List Located) (a b : Located) {p : Nat} {d : Directory}
    (first : xs.filterMap Located.directory = [])
    (rest : ys.filterMap Located.directory = [])
    (hit : a.directory = some (p,d)) (matchRows : d.entries =
      xs.filterMap Located.entry ++ ys.filterMap Located.entry)
    (footer : b.entry = none) (last : b.directory = none) :
    balance r Debt.start (xs++a::(ys++[b])) =
      price (tally r xs) (tally r ys) (r.pay a.chunk) (r.pay b.chunk) := by
  have head : (Debt.prior (xs.filterMap Located.entry).reverse).volume = Trade.mass xs := by
    simp [Debt.volume,Debt.live,Debt.bytes,Trade.mass,Debt.Budget.weight]
  have endAt : balance r (.due p d.repeated []) [b] = r.pay b.chunk := by
    rw [balance,balance,Debt.step,footer,last]
    change max (0+_) 0 = _
    simp
  have tail := trailing r ys [b] p d.repeated [] rest
  rw [List.append_nil,show Debt.bytes [] = 0 by rfl,Nat.add_zero,endAt] at tail
  rw [Debt.start,leading _ _ _ _ first,List.append_nil,show Debt.bytes [] = 0 by rfl,
    Nat.zero_add,balance,head,switch a hit _ _ matchRows,tail,price,measure,Nat.max_assoc]

theorem exact (r : Reader) (p : Profile) {s : Split} {d : Directory}
    (plain : s.Plain) (ok : s.pick = some d) :
    frameBill r p (s.file p d) = price (tally r s.left) (tally r s.right)
      (r.pay (s.slot d).chunk) (r.pay (s.lastRow d).chunk) := by
  have no := plain.2.1
  rw [List.filterMap_append,List.append_eq_nil_iff] at no
  have rows : d.entries = s.left.filterMap Located.entry ++ (s.moved d).filterMap Located.entry := by
    rw [Split.moved,rows_shift]
    exact congrArg Directory.entries (Split.picked ok).2
  have run := combine r s.left (s.moved d) (s.slot d) (s.lastRow d) (p := s.pos)
    no.1 (Split.shift_dir _ _ no.2) rfl rows rfl rfl
  rw [Split.moved,relocated] at run
  rw [frameBill,LayoutState.start,
    show (s.file p d).flags = p.convention.encode true from rfl,(p.convention.inverse true).1,
    ite_eq_left rfl,extended,Split.entries,Split.placement,List.append_assoc,List.cons_append]
  exact run

end RCompress.Container.Placement.Joint
