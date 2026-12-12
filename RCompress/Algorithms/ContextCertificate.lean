import RCompress.Algorithms.BrotliContext

/-!
Use one representative for each possible (Lut1,Lut2) pair. This
reduces the remaining finite check to fourteen columns per newer byte.
-/
namespace RCompress.Brotli.Context

def examples : List UInt8 := [0,1,16,33,48,64,65,97,127,128,192,224,240,255]

def samples (t : Tables) (x : UInt8) :=
  distinct (examples.map fun y => signature t (x,y))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem representative_keys : keys contextTables = examples.map (key contextTables) := by
  decide +kernel

theorem key_count : (keys contextTables).length = 14 := by
  rw [representative_keys,List.length_map]
  rfl

theorem key_compress {t : Tables} {a b : UInt8} (h : key t a = key t b) (x : UInt8) :
    signature t (x,a) = signature t (x,b) := by
  obtain ⟨f,g⟩ := Prod.mk.inj h
  simp only [signature,observe,contextID,f,g]

theorem sample_perm (x : UInt8) :
    (row contextTables x).Perm (samples contextTables x) := by
  rw [row,samples,List.perm_ext_iff_of_nodup (distinct_unique _) (distinct_unique _)]
  intro s
  constructor
  · intro m
    obtain ⟨y,rfl⟩ := row_witness m
    have present := key_in contextTables y
    rw [representative_keys] at present
    obtain ⟨z,hz,eq⟩ := List.mem_map.mp present
    exact mem_distinct.mpr (List.mem_map.mpr ⟨z,hz,key_compress eq x⟩)
  · intro m
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp (mem_distinct.mp m)
    exact mem_distinct.mpr (List.mem_map.mpr ⟨y,all_octets y,rfl⟩)

theorem reduced_census :
    (states contextTables).length = (octets.map fun x => (samples contextTables x).length).sum := by
  rw [states,List.length_flatMap]
  exact congrArg List.sum (List.map_congr_left (fun x _ => (sample_perm x).length_eq))

end RCompress.Brotli.Context
