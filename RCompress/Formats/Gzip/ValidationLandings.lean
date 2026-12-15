import RCompress.Formats.Gzip.ValidationCharge

namespace RCompress.Gzip.Subfields.Check.Landing

variable {s : List Nat} {i : Nat} {x y l h : UInt8} {bs : Bytes}

theorem choice (yes : Forces s i (x::y::l::h::bs)) (free : i+2 ∉ s)
    {k : Nat} (ok : k < 256) :
    256*h.toNat+k ≤ bs.length ∧
      Forces s (i+4+256*h.toNat+k) (bs.drop (256*h.toNat+k)) := by
  have hit := Check.all yes (UInt8.ofNat k) h ⟨fun seen => False.elim (free seen),fun _ => rfl⟩
  rw [amount,UInt8.toNat_ofNat',Nat.mod_eq_of_lt (by omega : k < 2^8),
    Nat.add_comm k,← Nat.add_assoc] at hit
  exact hit

theorem reserve (yes : Forces s i (x::y::l::h::bs)) (free : i+2 ∉ s) :
    256*h.toNat+513 ≤ bs.length := by
  have endAt := choice yes free (k := 255) (by decide)
  have edge := choice yes free (k := 254) (by decide)
  have pre := choice yes free (k := 253) (by decide)
  have need : 256*h.toNat+258 ≤ bs.length := by
    have len := positive (self edge.2)
    rw [← List.length_eq_zero_iff,List.length_drop] at len
    omega
  have live := self pre.2
  have last := self endAt.2
  have length : (bs.drop (256*h.toNat+253)).length = bs.length - (256*h.toNat+253) :=
    List.length_drop
  rw [show 256*h.toNat+255 = 256*h.toNat+253+2 by omega,← List.drop_drop] at last
  generalize bs.drop (256*h.toNat+253) = data at live last length
  rcases data with _|⟨a,_|⟨b,_|⟨c,_|⟨d,rest⟩⟩⟩⟩ <;>
    first | (simp at length;omega) | skip
  have charge := ((consume ..).mp live).2.1
  have no : d ≠ 0 := by
    change accept (c::d::rest) = true at last
    rcases rest with _|⟨u,_|⟨v,us⟩⟩
    · simp at length;omega
    · have := positive last;simp at this
    · exact ((consume ..).mp last).1
  have hpos : 0 < d.toNat := by
    have nz : d.toNat ≠ (0 : UInt8).toNat := fun eq => no (UInt8.toNat_inj.mp eq)
    rw [UInt8.toNat_zero] at nz;omega
  simp only [List.length_cons] at length
  unfold amount at charge
  omega

end RCompress.Gzip.Subfields.Check.Landing

namespace RCompress.Gzip.Subfields.Check.Landing

variable {s : List Nat} {i : Nat} {x y l h : UInt8} {bs : Bytes}

theorem strip (yes : Forces s i (x::y::l::h::bs)) (free : i+2 ∉ s)
    (size : (x::y::l::h::bs).length < 65536) {j : Nat} (pos : 1 ≤ j) (edge : j ≤ 258) :
    i+4+256*h.toNat+j ∈ s := by
  have room := reserve yes free
  simp only [List.length_cons] at size
  by_cases endAt : j ≤ 256
  · have hit := (choice yes free (k := j-1) (by omega)).2
    have needed := nonempty_second hit (by rw [List.length_drop];omega)
    rwa [show i+4+256*h.toNat+j = i+4+256*h.toNat+(j-1)+1 by omega]
  · have hit := (choice yes free (k := j-3) (by omega)).2
    have needed := short_high hit (by rw [List.length_drop];omega)
      (by rw [List.length_drop];omega)
    rwa [show i+4+256*h.toNat+j = i+4+256*h.toNat+(j-3)+3 by omega]

def extra (a : Nat) :=
  List.range' (a+1) 252 ++ [a+254,a+256,a+257,a+258]

theorem member {a j : Nat} (hit : j ∈ extra a) :
    1+a ≤ j ∧ j ≤ a+258 ∧ j ≠ a+253 ∧ j ≠ a+255 := by
  simp [extra,List.mem_range'] at hit
  rcases hit with ⟨k,le,rfl⟩|h
  · omega
  · omega

theorem unique (a : Nat) : (extra a).Nodup := by
  rw [extra,List.nodup_append]
  refine ⟨List.nodup_range' ..,?_,?_⟩
  · simp
  · intro i hi j hj
    obtain ⟨k,lt,rfl⟩ := List.mem_range'.mp hi
    simp at hj;omega

theorem length (a : Nat) : (extra a).length = 256 := by simp [extra]

theorem observed (yes : Forces s i (x::y::l::h::bs)) (free : i+2 ∉ s)
    (size : (x::y::l::h::bs).length < 65536) : extra (i+4+256*h.toNat) ⊆ s := by
  intro j hit
  have lim := member hit
  let a := i+4+256*h.toNat
  have eq : j = a+(j-a) := by unfold a;omega
  rw [eq]
  exact strip yes free size (by unfold a;omega) (by unfold a;omega)

end RCompress.Gzip.Subfields.Check.Landing

namespace RCompress.Gzip.Subfields.Check.Landing

variable {s : List Nat} {i : Nat} {x y l h : UInt8} {bs : Bytes}

def More (s : List Nat) (i : Nat) (l : UInt8) :=
  ∃ sites : List Nat, sites.Nodup ∧ sites ⊆ s ∧ sites.length = 256 ∧
    ∀ j ∈ sites, i+4 < j ∧ j < nextAt i l 255 ∧ j ∉ mustSee i l

theorem fresh {k a j : Nat} (hit : j ∈ extra (nextAt i l k + 4 + 256*a)) :
    j ∉ mustSee i l := by
  have h := member hit
  intro old
  simp only [mustSee,List.mem_append,List.mem_map,List.mem_range] at old
  rcases old with ⟨t,le,eq⟩|⟨t,le,eq⟩ <;> unfold nextAt at h eq <;> omega

theorem omitted (yes : Forces s i (x::y::l::h::bs)) (free : i+3 ∉ s)
    (limit : (x::y::l::h::bs).length < 65536) {k : Nat} (early : k < 255)
    (notSeen : nextAt i l k+2 ∉ s) : More s i l := by
  obtain ⟨force,live⟩ := landing yes free early
  have size : (bs.drop (l.toNat+256*k)).length = bs.length - (l.toNat+256*k) :=
    List.length_drop
  have len := positive (self force)
  rw [← List.length_eq_zero_iff] at len
  generalize bs.drop (l.toNat+256*k) = rest at force live size len
  rcases rest with _|⟨a,_|⟨b,_|⟨c,_|⟨d,data⟩⟩⟩⟩ <;>
    first | (simp at len live <;> omega) | skip
  have must := reserve force notSeen
  simp only [List.length_cons] at size limit
  have gap : k+d.toNat ≤ 253 := by omega
  have seen := observed force notSeen (by simp;omega)
  refine ⟨_,unique _,seen,length _,?_⟩
  intro j member'
  have h := member member'
  refine ⟨?_,?_,fresh member'⟩ <;> unfold nextAt at * <;> omega

end RCompress.Gzip.Subfields.Check.Landing

namespace RCompress.Gzip.Subfields.Check.Landing

variable {s : List Nat} {i : Nat} {x y l h : UInt8} {bs : Bytes}

theorem bonus (yes : Forces s i (x::y::l::h::bs)) (free : i+3 ∉ s)
    (limit : (x::y::l::h::bs).length < 65536) :
    ∃ j ∈ s, nextAt i l 0 + 3 ≤ j ∧ j < nextAt i l 1 := by
  by_cases seen : nextAt i l 0 + 3 ∈ s
  · exact ⟨_,seen,Nat.le_refl _,by unfold nextAt;omega⟩
  obtain ⟨force,live⟩ := landing yes free (k := 0) (by decide)
  have size : (bs.drop (l.toNat+256*0)).length = bs.length - (l.toNat+256*0) :=
    List.length_drop
  have len := positive (self force)
  rw [← List.length_eq_zero_iff] at len
  generalize bs.drop (l.toNat+256*0) = rest at force live size len
  rcases rest with _|⟨a,_|⟨b,_|⟨c,_|⟨d,data⟩⟩⟩⟩ <;>
    first | (simp at len live <;> omega) | skip
  have must := high force seen
  have hit := landing force seen (k := 0) (by decide)
  refine ⟨_,nonempty_second hit.1 hit.2,?_,?_⟩ <;>
    simp only [List.length_cons] at limit size <;> unfold nextAt <;> omega

def lows (i : Nat) (l : UInt8) := (List.range 255).map fun k => nextAt i l k+2

theorem complete (yes : Forces s i (x::y::l::h::bs)) (free : i+3 ∉ s)
    (limit : (x::y::l::h::bs).length < 65536)
    (each : ∀ k, k < 255 → nextAt i l k+2 ∈ s) : More s i l := by
  obtain ⟨j,member,lo,hi⟩ := bonus yes free limit
  refine ⟨j::lows i l,?_,?_,by simp [lows],?_⟩
  · rw [List.nodup_cons]
    constructor
    · intro hit
      obtain ⟨k,_,eq⟩ := List.mem_map.mp hit
      unfold nextAt at lo hi eq;omega
    · exact List.pairwise_map.mpr (List.nodup_range.imp (fun h eq =>
        h (by unfold nextAt at eq;omega)))
  · intro k hit
    rw [List.mem_cons] at hit
    rcases hit with rfl|other
    · exact member
    · obtain ⟨t,lt,rfl⟩ := List.mem_map.mp other
      exact each t (List.mem_range.mp lt)
  · intro r seen
    simp only [List.mem_cons,lows,List.mem_map,List.mem_range] at seen
    unfold nextAt at lo hi
    constructor
    · unfold nextAt at seen;omega
    constructor
    · unfold nextAt at seen ⊢;omega
    intro old
    simp only [mustSee,List.mem_append,List.mem_map,List.mem_range,nextAt] at old
    unfold nextAt at seen
    rcases seen with eq|⟨k,le,eq⟩ <;>
      rcases old with ⟨a,_,h1⟩|⟨a,_,h1⟩ <;> omega

theorem extra_sites (yes : Forces s i (x::y::l::h::bs)) (free : i+3 ∉ s)
    (limit : (x::y::l::h::bs).length < 65536) : More s i l := by
  apply Classical.byContradiction
  intro bad
  apply bad
  apply complete yes free limit
  intro k le
  apply Classical.byContradiction
  intro missing
  exact bad (omitted yes free limit le missing)

end RCompress.Gzip.Subfields.Check.Landing

namespace RCompress.Gzip.Subfields.Check.Landing

theorem charged {s : List Nat} {i : Nat} {x y l h : UInt8} {bs : Bytes}
    (yes : Forces s i (x::y::l::h::bs)) (free : i+3 ∉ s)
    (limit : (x::y::l::h::bs).length < 65536) :
    ∃ sites : List Nat, sites.Nodup ∧ sites ⊆ s ∧ sites.length = 765 ∧
      ∀ j ∈ sites, i+4 < j ∧ j < nextAt i l 255 := by
  obtain ⟨xs,nd,sub,len,props⟩ := extra_sites yes free limit
  refine ⟨mustSee i l ++ xs,List.nodup_append.mpr ⟨distinct ..,nd,?_⟩,
    List.append_subset.mpr ⟨mandatory yes free limit,sub⟩,?_,?_⟩
  · rintro a hit b member rfl
    exact (props _ member).2.2 hit
  · rw [List.length_append,counted,len]
  · intro j mem
    rcases List.mem_append.mp mem with old|new
    · exact in_target old
    · exact ⟨(props _ new).1,(props _ new).2.1⟩

end RCompress.Gzip.Subfields.Check.Landing

namespace RCompress.Gzip.Subfields.Check.Landing

theorem improved : Interior 764 := by
  intro s i x y l h bs yes free limit
  exact charged yes free limit

end RCompress.Gzip.Subfields.Check.Landing
