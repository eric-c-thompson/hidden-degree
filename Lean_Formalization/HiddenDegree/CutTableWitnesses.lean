import HiddenDegree.CutWitnessCertificate

/-! The two exhibited masks in every row of expected/cut_extrema.csv. -/
namespace HiddenDegree.CutTableWitnesses
open Walk CutWitnessCertificate

structure Witness where
  mask : Nat
  tail : List Nat
  costs : List Nat

structure Row where
  r : Nat
  total : Nat
  peak : Nat
  cut : Nat
  sumWitness : Witness
  cutWitness : Witness

set_option Elab.async false

def row_1 : Row := ⟨1,1,1,0,⟨7,[1],[0,1,0]⟩,⟨7,[1],[0,1,0]⟩⟩
def row_2 : Row := ⟨2,2,1,0,⟨21,[2],[0,0,2,0,0]⟩,⟨21,[2],[0,0,2,0,0]⟩⟩
def row_3 : Row := ⟨3,4,2,0,⟨79,[1,3],[0,1,0,3,2,0,0]⟩,⟨79,[1,3],[0,1,0,3,2,0,0]⟩⟩
def row_4 : Row := ⟨4,8,2,1,⟨495,[1,3,4],[0,1,0,3,2,3,0,1,0]⟩,⟨319,[1,2,4],[0,1,0,1,0,3,2,0,0]⟩⟩
def row_5 : Row := ⟨5,10,3,0,⟨1127,[1,5],[0,1,0,0,0,5,4,0,0,0,0]⟩,⟨1135,[1,3,5],[0,1,0,3,2,5,0,0,2,0,0]⟩⟩
def row_6 : Row := ⟨6,18,3,1,⟨7919,[1,3,5,6],[0,1,0,3,2,5,0,5,2,3,0,1,0]⟩,⟨4543,[1,2,4,6],[0,1,0,1,0,3,2,5,0,0,2,0,0]⟩⟩
def row_7 : Row := ⟨7,20,4,2,⟨19391,[1,2,4,7],[0,1,0,1,0,3,2,7,0,5,0,3,0,0,0]⟩,⟨17145,[3,7,2],[0,0,2,3,0,1,0,7,0,5,4,0,0,0,0]⟩⟩
def row_8 : Row := ⟨8,32,4,3,⟨126703,[1,3,5,7,8],[0,1,0,3,2,5,0,7,2,7,0,5,2,3,0,1,0]⟩,⟨68591,[1,3,8,4],[0,1,0,3,2,3,0,1,0,7,0,5,4,0,0,0,0]⟩⟩
def row_9 : Row := ⟨9,34,5,2,⟨310207,[1,2,4,9,6],[0,1,0,1,0,3,2,5,0,9,2,7,0,5,0,3,0,0,0]⟩,⟨265977,[3,5,9,2],[0,0,2,3,0,1,0,3,2,9,0,7,6,0,4,0,0,0,0]⟩⟩
def row_10 : Row := ⟨10,50,5,3,⟨2027247,[1,3,5,7,9,10],[0,1,0,3,2,5,0,7,2,9,0,9,2,7,0,5,2,3,0,1,0]⟩,⟨1063919,[1,3,6,4,10],[0,1,0,3,2,3,0,1,0,3,2,9,0,7,6,0,4,0,0,0,0]⟩⟩
def row_11 : Row := ⟨11,52,6,4,⟨4963263,[1,2,4,8,11,6],[0,1,0,1,0,3,2,5,0,7,2,11,0,9,2,7,0,5,0,3,0,0,0]⟩,⟨4239281,[4,5,11,2],[0,0,2,0,0,5,2,3,0,1,0,11,0,9,0,7,6,0,0,0,0,0,0]⟩⟩
def row_12 : Row := ⟨12,72,6,5,⟨32435951,[1,3,5,7,9,11,12],[0,1,0,3,2,5,0,7,2,9,0,11,2,11,0,9,2,7,0,5,2,3,0,1,0]⟩,⟨16957167,[1,3,5,6,12],[0,1,0,3,2,5,0,5,2,3,0,1,0,11,0,9,0,7,6,0,0,0,0,0,0]⟩⟩
def row_13 : Row := ⟨13,74,7,4,⟨79412159,[1,2,4,8,13,6,10],[0,1,0,1,0,3,2,5,0,7,2,9,0,13,2,11,0,9,2,7,0,5,0,3,0,0,0]⟩,⟨67301297,[4,5,7,13,2],[0,0,2,0,0,5,2,3,0,1,0,3,2,13,0,11,0,9,8,0,6,0,0,0,0,0,0]⟩⟩
def row_14 : Row := ⟨14,98,7,5,⟨518975215,[1,3,5,7,9,11,13,14],[0,1,0,3,2,5,0,7,2,9,0,11,2,13,0,13,2,11,0,9,2,7,0,5,2,3,0,1,0]⟩,⟨269205231,[1,3,5,6,8,14],[0,1,0,3,2,5,0,5,2,3,0,1,0,3,2,13,0,11,0,9,8,0,6,0,0,0,0,0,0]⟩⟩
def row_15 : Row := ⟨15,100,8,6,⟨1270594495,[1,2,4,8,12,15,6,10],[0,1,0,1,0,3,2,5,0,7,2,9,0,11,2,15,0,13,2,11,0,9,2,7,0,5,0,3,0,0,0]⟩,⟨1076558737,[4,7,15,2,6],[0,0,2,0,0,0,2,7,0,5,2,3,0,1,0,15,0,13,0,11,0,9,8,0,0,0,0,0,0,0,0]⟩⟩
def row_16 : Row := ⟨16,128,8,7,⟨8303603439,[1,3,5,7,9,11,13,15,16],[0,1,0,3,2,5,0,7,2,9,0,11,2,13,0,15,2,15,0,13,2,11,0,9,2,7,0,5,2,3,0,1,0]⟩,⟨4306235119,[1,3,5,7,16,8],[0,1,0,3,2,5,0,7,2,7,0,5,2,3,0,1,0,15,0,13,0,11,0,9,8,0,0,0,0,0,0,0,0]⟩⟩
def row_17 : Row := ⟨17,130,9,6,⟨20329511871,[1,2,4,8,12,17,6,10,14],[0,1,0,1,0,3,2,5,0,7,2,9,0,11,2,13,0,17,2,15,0,13,2,11,0,9,2,7,0,5,0,3,0,0,0]⟩,⟨17191336849,[4,7,9,17,2,6],[0,0,2,0,0,0,2,7,0,5,2,3,0,1,0,3,2,17,0,15,0,13,0,11,10,0,8,0,0,0,0,0,0,0,0]⟩⟩
def row_18 : Row := ⟨18,162,9,7,⟨132857655023,[1,3,5,7,9,11,13,15,17,18],[0,1,0,3,2,5,0,7,2,9,0,11,2,13,0,15,2,17,0,17,2,15,0,13,2,11,0,9,2,7,0,5,2,3,0,1,0]⟩,⟨68765347567,[1,3,5,7,10,8,18],[0,1,0,3,2,5,0,7,2,7,0,5,2,3,0,1,0,3,2,17,0,15,0,13,0,11,10,0,8,0,0,0,0,0,0,0,0]⟩⟩
def row_19 : Row := ⟨19,164,10,8,⟨325272189887,[1,2,4,8,12,16,19,6,10,14],[0,1,0,1,0,3,2,5,0,7,2,9,0,11,2,13,0,15,2,19,0,17,2,15,0,13,2,11,0,9,2,7,0,5,0,3,0,0,0]⟩,⟨275057195793,[4,8,9,19,2,6],[0,0,2,0,0,0,2,0,0,9,2,7,0,5,2,3,0,1,0,19,0,17,0,15,0,13,0,11,10,0,0,0,0,0,0,0,0,0,0]⟩⟩
def row_20 : Row := ⟨20,200,10,9,⟨2125722480367,[1,3,5,7,9,11,13,15,17,19,20],[0,1,0,3,2,5,0,7,2,9,0,11,2,13,0,15,2,17,0,19,2,19,0,17,2,15,0,13,2,11,0,9,2,7,0,5,2,3,0,1,0]⟩,⟨1100228783855,[1,3,5,7,9,10,20],[0,1,0,3,2,5,0,7,2,9,0,9,2,7,0,5,2,3,0,1,0,19,0,17,0,15,0,13,0,11,10,0,0,0,0,0,0,0,0,0,0]⟩⟩
def row_21 : Row := ⟨21,202,11,8,⟨5204355038143,[1,2,4,8,12,16,21,6,10,14,18],[0,1,0,1,0,3,2,5,0,7,2,9,0,11,2,13,0,15,2,17,0,21,2,19,0,17,2,15,0,13,2,11,0,9,2,7,0,5,0,3,0,0,0]⟩,⟨4398766865169,[4,8,9,11,21,2,6],[0,0,2,0,0,0,2,0,0,9,2,7,0,5,2,3,0,1,0,3,2,21,0,19,0,17,0,15,0,13,12,0,10,0,0,0,0,0,0,0,0,0,0]⟩⟩
def row_22 : Row := ⟨22,242,11,9,⟨34011559685871,[1,3,5,7,9,11,13,15,17,19,21,22],[0,1,0,3,2,5,0,7,2,9,0,11,2,13,0,15,2,17,0,19,2,21,0,21,2,19,0,17,2,15,0,13,2,11,0,9,2,7,0,5,2,3,0,1,0]⟩,⟨17595067461359,[1,3,5,7,9,10,12,22],[0,1,0,3,2,5,0,7,2,9,0,9,2,7,0,5,2,3,0,1,0,3,2,21,0,19,0,17,0,15,0,13,12,0,10,0,0,0,0,0,0,0,0,0,0]⟩⟩

def table : List Row := [row_1,row_2,row_3,row_4,row_5,row_6,row_7,row_8,row_9,row_10,row_11,row_12,row_13,row_14,row_15,row_16,row_17,row_18,row_19,row_20,row_21,row_22]

def Witness.ready (s : Witness) (r : Nat) :=
  checks (labels r s.mask) s.tail s.costs &&
    (0::s.tail).contains r && (0::s.tail).all (fun x => decide (x≤r))

def Row.check (row : Row) : Bool :=
  let r := row.r
  let a := row.sumWitness
  let c := row.cutWitness
  let A := labels r a.mask
  let C := labels r c.mask
  a.ready r && c.ready r && (sum A a.costs == row.total) && decide (row.cut<r) &&
    (crossings C c.costs row.cut == row.peak) &&
    (List.range r).all (fun k => decide (crossings C c.costs k≤row.peak))

set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

private theorem row_1_ok : Row.check row_1=true := by decide +kernel

private theorem row_2_ok : Row.check row_2=true := by decide +kernel

private theorem row_3_ok : Row.check row_3=true := by decide +kernel

private theorem row_4_ok : Row.check row_4=true := by decide +kernel

private theorem row_5_ok : Row.check row_5=true := by decide +kernel

private theorem row_6_ok : Row.check row_6=true := by decide +kernel

private theorem row_7_ok : Row.check row_7=true := by decide +kernel

private theorem row_8_ok : Row.check row_8=true := by decide +kernel

private theorem row_9_ok : Row.check row_9=true := by decide +kernel

private theorem row_10_ok : Row.check row_10=true := by decide +kernel

private theorem row_11_ok : Row.check row_11=true := by decide +kernel

private theorem row_12_ok : Row.check row_12=true := by decide +kernel

private theorem row_13_ok : Row.check row_13=true := by decide +kernel

private theorem row_14_ok : Row.check row_14=true := by decide +kernel

private theorem row_15_ok : Row.check row_15=true := by decide +kernel

private theorem row_16_ok : Row.check row_16=true := by decide +kernel

private theorem row_17_ok : Row.check row_17=true := by decide +kernel

private theorem row_18_ok : Row.check row_18=true := by decide +kernel

private theorem row_19_ok : Row.check row_19=true := by decide +kernel

private theorem row_20_ok : Row.check row_20=true := by decide +kernel

private theorem row_21_ok : Row.check row_21=true := by decide +kernel

private theorem row_22_ok : Row.check row_22=true := by decide +kernel

theorem checked_table : table.all Row.check = true := by
  simp only [table,List.all_cons,List.all_nil,row_1_ok,row_2_ok,row_3_ok,row_4_ok,row_5_ok,row_6_ok,row_7_ok,row_8_ok,row_9_ok,row_10_ok,row_11_ok,row_12_ok,row_13_ok,row_14_ok,row_15_ok,row_16_ok,row_17_ok,row_18_ok,row_19_ok,row_20_ok,row_21_ok,row_22_ok,Bool.and_true]

private theorem Witness.sound {w : Witness} {r : Nat} (ok : w.ready r=true) :
    checks (labels r w.mask) w.tail w.costs=true ∧ Geometry r (labels r w.mask) := by
  obtain ⟨⟨cert,hit⟩,small⟩ := (by simpa only [Witness.ready,Bool.and_eq_true,List.contains_iff_mem] using ok :
    (checks (labels r w.mask) w.tail w.costs=true ∧ r∈0::w.tail) ∧ _)
  exact ⟨cert,geometry cert hit small⟩

/-- The first mask attains the published bill and the second mask attains the
published cut value, with all cuts of the second mask checked. -/
theorem mathematical_values (row : Row) (mem : row∈table) :
    let A := labels row.r row.sumWitness.mask
    let C := labels row.r row.cutWitness.mask
    Geometry row.r A ∧ Geometry row.r C ∧ independentWitnessCost A=row.total ∧
      row.cut<row.r ∧ crossingMultiplicity C row.cut=row.peak ∧
      ∀ k<row.r,crossingMultiplicity C k≤row.peak := by
  have ok := List.all_eq_true.mp checked_table row mem
  simp only [Row.check,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨a,c⟩,total⟩,cut⟩,peak⟩,bound⟩ := ok
  obtain ⟨aa,ag⟩ := Witness.sound a
  obtain ⟨cc,cg⟩ := Witness.sound c
  exact ⟨ag,cg,(sum_eq aa).trans total,cut,(crossing_eq cc _).trans peak,fun k hk => by
    rw [crossing_eq cc]; exact of_decide_eq_true (List.all_eq_true.mp bound k (List.mem_range.mpr hk))⟩

end HiddenDegree.CutTableWitnesses
