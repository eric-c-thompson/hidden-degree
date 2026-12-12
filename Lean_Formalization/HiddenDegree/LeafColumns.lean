import HiddenDegree.Pairing
import HiddenDegree.ProgressionFreeStars

namespace HiddenDegree.LeafColumns
open Walk ProgressionFreeStars Pairing
noncomputable section

def leaves (k : Nat) := (Finset.range k).image (fun j => 2*j+1)
def labelsAt (k : Nat) := labels (leaves k)

theorem leaf_iff (k x : Nat) : x∈leaves k ↔ x%2=1 ∧ x<2*k := by
  simp only [leaves,Finset.mem_image,Finset.mem_range]
  constructor
  · rintro ⟨j,h,rfl⟩; omega
  · intro h; exact ⟨x/2,by omega,by omega⟩

theorem label_iff (k a : Nat) : a∈labelsAt k ↔
    a=0 ∨ (a%2=1 ∧ a<2*k) ∨ (a%4=2 ∧ a<4*k) := by
  rw [labelsAt,mem_labels,leaf_iff]
  simp only [leaf_iff]
  constructor
  · rintro (h|h|⟨x,h,rfl⟩) <;> omega
  · rintro (h|h|h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨a/2,by omega,by omega⟩)

theorem vertex_iff (k x : Nat) : 2*x∈labelsAt k ↔ x=0 ∨ x∈leaves k := by
  rw [label_iff,leaf_iff]; omega

theorem leaf_clique {k x y : Nat} (hx : x∈leaves k) (hy : y∈leaves k) :
    x+y∈labelsAt k ↔ x%4=y%4 := by
  rw [leaf_iff] at hx hy
  rw [label_iff]
  omega

def column (p : Nat) : Nat → List Nat
  | 0 => []
  | k+1 => if (2*k+1)%4=p then (2*k+1)::column p k else column p k

theorem in_column (p k x : Nat) : x∈column p k ↔ x∈leaves k ∧ x%4=p := by
  rw [leaf_iff]
  induction k with
  | zero => simp [column]
  | succ k ih =>
    rw [column]
    split <;> simp only [List.mem_cons,ih] <;> omega

theorem sorted_column (p k : Nat) : (column p k).Pairwise (·>·) := by
  induction k with
  | zero => exact .nil
  | succ k ih =>
    rw [column]; split
    · refine List.pairwise_cons.mpr ⟨?_,ih⟩
      intro x hx
      have := (leaf_iff ..).mp ((in_column ..).mp hx).1
      omega
    · exact ih

def charge (k : Nat) := (alternate (column 1 k)).sum+(alternate (column 3 k)).sum
def candidate (k : Nat) := 1+2*charge k

theorem four_columns (k : Nat) :
    (column 1 (k+4)=(2*k+5)::(2*k+1)::column 1 k ∧
      column 3 (k+4)=(2*k+7)::(2*k+3)::column 3 k) ∨
    (column 3 (k+4)=(2*k+5)::(2*k+1)::column 3 k ∧
      column 1 (k+4)=(2*k+7)::(2*k+3)::column 1 k) := by
  have residue (i : Nat) : (2*(k+i)+1)%4=(2*(k%2)+2*i+1)%4 := by
    rw [show 2*(k+i)+1=4*(k/2)+(2*(k%2)+2*i+1) by omega,Nat.mul_add_mod]
  have r0 : (2*k+1)%4=(2*(k%2)+1)%4 := by simpa using residue 0
  rcases (by omega : k%2=0 ∨ k%2=1) with h|h
  · left
    norm_num [column,residue 3,residue 2,residue 1,r0,h] <;> omega
  · right
    norm_num [column,residue 3,residue 2,residue 1,r0,h] <;> omega

theorem four_more (k : Nat) : candidate (k+4)=candidate k+8*k+24 := by
  have grow {p x y : Nat} (h : column p (k+4)=x::y::column p k) :
      (alternate (column p (k+4))).sum=x+(alternate (column p k)).sum := by
    rw [h,alternate,List.sum_cons]
  unfold candidate charge
  rcases four_columns k with ⟨a,b⟩|⟨a,b⟩ <;> rw [grow a,grow b] <;> omega

theorem initial_values : candidate 0=1 ∧ candidate 1=3 ∧ candidate 2=9 ∧ candidate 3=17 := by decide

theorem closed_form (k : Nat) : candidate k=
    (k+1)^2+(if k%4=3 then 1 else 0)-(if k%4=1 then 1 else 0) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases small : k<4
    · interval_cases k <;> decide
    obtain ⟨n,rfl⟩ : ∃ n,k=n+4 := ⟨k-4,by omega⟩
    have eq : (n+4+1)^2=(n+1)^2+8*n+24 := by ring
    have pos : 0<(n+1)^2 := by positivity
    rw [four_more,ih n (by omega),eq]
    split_ifs <;> omega

end
end HiddenDegree.LeafColumns
