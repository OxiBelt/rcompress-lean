import RCompress.Formats.Brotli.Reference.ExactPrice

namespace RCompress.Brotli.Singleton
open Wire Encode

abbrev Key := Bool × ConfigId
def key (x : Choice) : Key := (x.window.large,x.config)

def windowBase (l : Bool) : Nat := if l then 14 else 1

def could (a : Key) (d k : Nat) :=
  let p := params a.1 a.2
  let base := windowBase a.1+field a.1 a.2
  decide (base ≤ k ∧ d ≤ max 16 (reach p (min p.cap (k-base))))

theorem possible {x : Choice} {d k : Nat} (legal : x.Valid d) (size : x.price ≤ k) :
    could (key x) d k := by
  have hi : (if x.window.large then 14 else 1) ≤ x.window.wire.length := by
    split
    next big => exact Nat.le_of_eq ((windowCharge _).2 big).symm
    next small => exact (windowCharge _).1 (Bool.eq_false_iff.mpr small)
  change windowBase x.window.large ≤ _ at hi
  have low := furthest legal.2
  have budget := (params x.window.large x.config).bit_limit legal.2.1
  unfold Choice.price fee at size
  simp only [could,key]
  apply decide_eq_true
  let p := params x.window.large x.config
  let w := windowBase x.window.large+field x.window.large x.config
  change w ≤ k ∧ d ≤ max 16 (reach p (min p.cap (k-w)))
  have h : p.bits x.index.code ≤ min p.cap (k-w) := by
    unfold p w;omega
  have better := monotone p h
  change d ≤ max 16 (reach p (p.bits x.index.code)) at low
  exact ⟨by unfold w;omega,by omega⟩

def four : List Key := [(false,start),(false,medium),(false,long),(false,last)]
def menu : List Key := (true,wide) :: four

def Covers (ps : List Key) :=
  ∀ d, 0 < d → d ≤ wideMax → ∃ x, key x ∈ ps ∧ x.Valid d ∧ x.price ≤ (choose d).price

theorem enough : Covers menu := by
  intro d lo hi
  refine ⟨choose d,?_,selection lo hi,Nat.le_refl _⟩
  unfold choose ordinary
  repeat' split
  all_goals simp [menu,four,key,normalWindow,extendedWindow,numericPick]

def exampleAt (i : Fin 4) := ([16,48,112,536871000] : List Nat)[i.val]'(by simp)
def required (i : Fin 4) := four[i.val]'(by simp [four])

set_option maxHeartbeats 5000000 in
theorem unique : ∀ l : Bool, ∀ p : Fin 4, ∀ q : Fin 16, ∀ j : Fin 4,
    could (l,p,q) (exampleAt j) (choose (exampleAt j)).price → (l,p,q) = required j := by
  decide +kernel

theorem mandatory {ps : List Key} (ok : Covers ps) (j : Fin 4) : required j ∈ ps := by
  have h : ∀ k : Fin 4, 0 < exampleAt k ∧ exampleAt k ≤ wideMax := by decide +kernel
  obtain ⟨x,member,fit,price⟩ := ok _ (h j).1 (h j).2
  have eq := unique x.window.large x.config.1 x.config.2 j (possible fit price)
  exact eq ▸ member

theorem minimum {ps : List Key} (ok : Covers ps) : 5 ≤ ps.length := by
  obtain ⟨x,hit,good,_⟩ := ok 536871001 (by decide) (by decide)
  have flag : x.window.large = true := by
    by_cases yes : x.window.large = true
    · exact yes
    have h := good.2
    rw [Bool.eq_false_iff.mpr yes] at h
    have := (regularLow h).2.2
    unfold ordinaryMax at this
    omega
  have nodup : (key x :: four).Nodup := by
    exact List.nodup_cons.mpr ⟨by simp [four,key,flag],by unfold four;decide +kernel⟩
  have all : ∀ k ∈ key x :: four, k ∈ ps := by
    rw [List.forall_mem_cons]
    refine ⟨hit,?_⟩
    simp only [four,List.forall_mem_cons,List.not_mem_nil]
    exact ⟨mandatory ok 0,mandatory ok 1,mandatory ok 2,mandatory ok 3,fun _ h => h.elim⟩
  exact nodup.length_le_of_subset (fun {k} h => all k h)

end RCompress.Brotli.Singleton
