import HiddenDegree.GridBands
import HiddenDegree.WalkRealizability

/-! The reachable component of the separated-band ladder. The hypotheses
are also the arithmetic facts used by the rooted induced-path transfer. -/
namespace HiddenDegree.LadderHeights
open Walk GridBands GridEncoding

structure Centers (n H : Nat) where
  v : Nat → Nat
  positive : 0<H
  origin : v 0=0
  injective : ∀ i≤n,∀ j≤n,v i=v j → i=j
  multiple : ∀ i,64∣v i
  bands : ∀ i≤n,(i%2=0 ∧ v i<64*H) ∨ (i%2=1 ∧ 640*H≤v i ∧ v i<704*H)
  diagonal : ∀ i≤n,∀ j≤n,∀ k≤n,v i+v j=2*v k → i=k ∧ j=k
  consecutive : ∀ i≤n,∀ j≤n,∀ k<n,v i+v j=v k+v (k+1) → i+1=j ∨ j+1=i

def grid (d m : Nat) (hm : 2≤m) : Centers (m^d-1) (height d m) where
  v := center (by omega) d
  positive := by unfold height; positivity
  origin := center_zero .. 
  injective := by
    intro i hi j hj eq
    have size : 0<m^d := pow_pos (by omega) d
    have e := unique_double hm (by omega : i<m^d) (by omega : i<m^d) (by omega : j<m^d)
      (by rw [eq,two_mul])
    exact e.1
  multiple := fun _ => dvd_mul_right ..
  bands := fun i _ => band (encode_lt hm (GridPath.snake (by omega) d i))
  diagonal := by
    intro i hi j hj k hk eq
    have size : 0<m^d := pow_pos (by omega) d
    exact unique_double hm (by omega) (by omega) (by omega) eq
  consecutive := by
    intro i hi j hj k hk eq
    have size : 0<m^d := pow_pos (by omega) d
    have cases := unique_adjacent hm (by omega : i<m^d) (by omega : j<m^d) (by omega : k+1<m^d) eq
    omega

def group (v : Nat → Nat) (i : Nat) : Finset Nat :=
  if i=0 then {v i,v i+4} else {v i-4,v i,v i+4}
def intended (v : Nat → Nat) (n : Nat) := (Finset.range (n+1)).biUnion (group v)
noncomputable def labels (v : Nat → Nat) (n : Nat) :=
  (insert 4 (((intended v n).image (2*·)) ∪ ((Finset.range n).image (fun i => v i+v (i+1))))).toList

theorem mem_intended {v n x} : x∈intended v n ↔ ∃ i≤n,x∈group v i := by
  simp only [intended,Finset.mem_biUnion,Finset.mem_range,Nat.lt_succ_iff]

theorem mem_group {v i x} : x∈group v i ↔ (0<i ∧ x=v i-4) ∨ x=v i ∨ x=v i+4 := by
  unfold group
  split_ifs <;> simp_all <;> omega

theorem mem_labels {v n s} : s∈labels v n ↔
    s=4 ∨ (∃ p∈intended v n,2*p=s) ∨ ∃ i<n,v i+v (i+1)=s := by
  simp [labels]

theorem positive_center {n H} (C : Centers n H) {i} (hi : i≤n) (nz : 0<i) : 64≤C.v i := by
  have ne : C.v i≠0 := fun e => (Nat.ne_of_gt nz) (C.injective i hi 0 (Nat.zero_le _) (e.trans C.origin.symm))
  obtain ⟨k,hk⟩ := C.multiple i
  omega

theorem vertex_band {n H} (C : Centers n H) {x} (hx : x∈intended C.v n) :
    x≤64*H+4 ∨ (640*H≤x+4 ∧ x≤704*H+4) := by
  obtain ⟨i,hi,group⟩ := mem_intended.mp hx
  have g := mem_group.mp group
  have b := C.bands i hi
  omega

theorem label_band {n H} (C : Centers n H) {s} (hs : s∈labels C.v n) :
    s≤128*H+8 ∨ (640*H≤s+8 ∧ s≤768*H+8) ∨ (1280*H≤s+8 ∧ s≤1408*H+8) := by
  rcases mem_labels.mp hs with rfl | ⟨p,hp,rfl⟩ | ⟨i,hi,rfl⟩
  · omega
  · have := vertex_band C hp; omega
  · have := C.bands i (by omega)
    have := C.bands (i+1) hi
    omega

theorem divisible_vertex {n H} (C : Centers n H) {x} (hx : x∈intended C.v n) : 4∣x := by
  obtain ⟨i,hi,h⟩ := mem_intended.mp hx
  have g := mem_group.mp h
  obtain ⟨k,hk⟩ := C.multiple i
  omega

theorem divisible_label {n H} (C : Centers n H) {s} (hs : s∈labels C.v n) : 4∣s := by
  rcases mem_labels.mp hs with rfl | ⟨p,hp,rfl⟩ | ⟨i,hi,rfl⟩
  · decide
  · have := divisible_vertex C hp; omega
  · have := C.multiple i
    have := C.multiple (i+1)
    omega

theorem formal {n H} (C : Centers n H) (x : Nat) : 2*x∈labels C.v n ↔
    x∈intended C.v n ∨ x=2 ∨ ∃ i<n,2*x=C.v i+C.v (i+1) := by
  rw [mem_labels]
  constructor
  · rintro (a | ⟨p,h,e⟩ | ⟨i,h,e⟩)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inl ((show p=x by omega) ▸ h)
    · exact Or.inr (Or.inr ⟨_,h,e.symm⟩)
  · rintro (p | rfl | ⟨i,h,e⟩)
    · exact Or.inr (Or.inl ⟨_,p,rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨_,h,e.symm⟩)

private theorem midpoint {n H} (C : Centers n H) {i x} (hi : i<n) (eq : 2*x=C.v i+C.v (i+1)) :
    320*H≤x ∧ x≤384*H := by
  have := C.bands i (by omega)
  have := C.bands (i+1) hi
  omega

theorem component {n H} (C : Centers n H) (x) :
    Reaches (labels C.v n) 0 x ↔ x∈intended C.v n := by
  let A := labels C.v n
  have vertex {i p} (hi : i≤n) (hp : (0<i ∧ p=C.v i-4) ∨ p=C.v i ∨ p=C.v i+4) :
      p∈intended C.v n := mem_intended.mpr ⟨i,hi,mem_group.mpr hp⟩
  have double {p} (hp : p∈intended C.v n) : 2*p∈A := mem_labels.mpr (Or.inr (Or.inl ⟨_,hp,rfl⟩))
  have zero : 0∈intended C.v n := vertex (i := 0) (Nat.zero_le _) (Or.inr (Or.inl C.origin.symm))
  constructor
  · intro hx
    induction hx with
    | refl => exact zero
    | @step a b _ hb _ edge ih =>
      rcases (formal C b).mp hb with yes | rfl | ⟨i,hi,mid⟩
      · exact yes
      · have := divisible_vertex C ih
        have := divisible_label C edge
        omega
      · exact False.elim (mixed_bands C.positive (midpoint C hi mid) (vertex_band C ih) (label_band C edge) (Nat.add_comm b a))
  · intro hx
    have paths (i) (hi : i≤n) : Reaches A 0 (C.v i) ∧ Reaches A 0 (C.v i+4) ∧
        (0<i → Reaches A 0 (C.v i-4)) := by
      induction i with
      | zero =>
        have z : Reaches A 0 0 := .refl (double zero)
        have right := vertex (i := 0) hi (Or.inr (Or.inr rfl))
        rw [C.origin] at right ⊢
        exact ⟨z,.step z (double right) (by decide) (mem_labels.mpr (Or.inl rfl)),by omega⟩
      | succ i ih =>
        obtain ⟨old,oldRight,_⟩ := ih (by omega)
        have newpos := positive_center C hi (Nat.succ_pos i)
        have newV := vertex hi (Or.inr (Or.inl rfl))
        have left := vertex hi (Or.inl ⟨Nat.succ_pos i,rfl⟩)
        have right := vertex hi (Or.inr (Or.inr rfl))
        have diff : C.v i≠C.v (i+1) := fun e => Nat.ne_of_lt (Nat.lt_succ_self i) (C.injective i (by omega) (i+1) hi e)
        have link : C.v i+C.v (i+1)∈A := mem_labels.mpr (Or.inr (Or.inr ⟨i,hi,rfl⟩))
        have shiftedEdge : C.v i+4+(C.v (i+1)-4)∈A := by rwa [show C.v i+4+(C.v (i+1)-4)=C.v i+C.v (i+1) by omega]
        have m₁ := C.multiple i
        have m₂ := C.multiple (i+1)
        have leftPath : Reaches A 0 (C.v (i+1)-4) := .step oldRight (double left) (by omega) shiftedEdge
        have chord : C.v (i+1)-4+(C.v (i+1)+4)∈A := by
          rw [show C.v (i+1)-4+(C.v (i+1)+4)=2*C.v (i+1) by omega]
          exact double newV
        exact ⟨.step old (double newV) diff link,.step leftPath (double right) (by omega) chord,fun _ => leftPath⟩
    obtain ⟨i,hi,group⟩ := mem_intended.mp hx
    obtain ⟨central,right,left⟩ := paths i hi
    rcases mem_group.mp group with ⟨pos,rfl⟩ | rfl | rfl
    · exact left pos
    · exact central
    · exact right

theorem realizable {n H} (C : Centers n H) : OddWalkRealizable (labels C.v n) := by
  have around {i p} (hi : i≤n) (hp : (0<i ∧ p=C.v i-4) ∨ p=C.v i ∨ p=C.v i+4) :
      Reaches (labels C.v n) 0 p := (component C _).mpr (mem_intended.mpr ⟨i,hi,mem_group.mpr hp⟩)
  have zero := around (i := 0) (Nat.zero_le _) (Or.inr (Or.inl C.origin.symm))
  apply (root_component_criterion _).mpr
  refine ⟨zero.formal,?_⟩
  intro s hs
  rcases mem_labels.mp hs with rfl | ⟨p,hp,rfl⟩ | ⟨i,hi,rfl⟩
  · exact ⟨0,4,zero,around (i := 0) (Nat.zero_le _) (Or.inr (Or.inr (by rw [C.origin]))),rfl⟩
  · exact ⟨p,p,(component C _).mpr hp,(component C _).mpr hp,by omega⟩
  · exact ⟨_,_,around (i := i) (by omega) (Or.inr (Or.inl rfl)),around hi (Or.inr (Or.inl rfl)),rfl⟩

end HiddenDegree.LadderHeights
