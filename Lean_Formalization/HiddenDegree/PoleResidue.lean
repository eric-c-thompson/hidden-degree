import HiddenDegree.ResidualEdges

namespace HiddenDegree.TwoPoleDegree
open Walk FigureTwo CollapseFamily EulerMultiset Residual
open private incidence_add incidence_cons from HiddenDegree.EulerMultiset
noncomputable section

/-- One copy of each compulsory spoke up to the nth leaf. -/
def spokes (q : Nat) : Nat → Multiset (Sym2 Nat)
  | 0 => 0
  | n+1 => s(0,2*n+1) ::ₘ s(2*n+1,2*q) ::ₘ spokes q n

theorem in_spokes (q n : Nat) (e : Sym2 Nat) : e∈spokes q n ↔
    ∃ i<n,e=s(0,2*i+1) ∨ e=s(2*i+1,2*q) := by
  induction n with
  | zero => simp [spokes]
  | succ n ih =>
    rw [spokes,Multiset.mem_cons,Multiset.mem_cons,ih]
    constructor
    · rintro (h|h|⟨i,lt,h⟩)
      · exact ⟨n,by omega,Or.inl h⟩
      · exact ⟨n,by omega,Or.inr h⟩
      · exact ⟨i,by omega,h⟩
    · rintro ⟨i,lt,h⟩
      by_cases eq : i=n
      · subst i; tauto
      · exact Or.inr (Or.inr ⟨i,by omega,h⟩)

theorem distinct_spokes {q : Nat} (pos : 0<q) (n : Nat) : (spokes q n).Nodup := by
  induction n with
  | zero => simp [spokes]
  | succ n ih =>
    rw [spokes,Multiset.nodup_cons,Multiset.nodup_cons,Multiset.mem_cons,in_spokes,in_spokes]
    simp only [Sym2.eq_iff]
    refine ⟨?_,?_,ih⟩
    · rintro (h|⟨i,lt,h⟩) <;> omega
    · rintro ⟨i,lt,h⟩; omega

theorem every_spoke {q : Nat} (pos : 0<q) {ks : List Nat}
    (supp : ∀ n,n∈emissions 0 0 ks ↔ n∈twoPoleLabels q) :
    spokes q q≤Residual.edges 0 ks := by
  apply (Multiset.le_iff_subset (distinct_spokes pos _)).mpr
  intro e he
  obtain ⟨i,hi,h⟩ := (in_spokes ..).mp he
  obtain ⟨left,right⟩ := forced_spokes pos supp (h := 2*i+1) (by omega) (by omega)
  rcases h with rfl|rfl
  · exact edge_of_step (by omega) left
  · rw [Sym2.eq_swap]; exact edge_of_step (by omega) right

theorem spokes_cost {q n : Nat} (le : n≤q) : cost (spokes q n)=n*(2*q) := by
  induction n with
  | zero => simp [spokes,cost]
  | succ n ih =>
    rw [spokes,cons_cost,cons_cost,ih (by omega),Nat.succ_mul n (2*q)]
    unfold distance; omega

theorem spokes_parity {q : Nat} (pos : 0<q) (n z : Nat) :
    incidence (spokes q n) z%2=if z=0 ∨ z=2*q then n%2 else 0 := by
  induction n with
  | zero => simp [spokes,incidence]
  | succ n ih =>
    rw [spokes,incidence_cons,incidence_cons]
    split_ifs at ih ⊢ <;> omega

/-- Removing precisely the compulsory copies from any tour at odd q
leaves the poles as its only odd vertices. A simple residual path connects
them and its weight is bounded below by their separation. -/
theorem residual_path {q : Nat} (odd : q%2=1) {ks : List Nat} (closed : OddAdmissible ks)
    (supp : ∀ n,n∈emissions 0 0 ks ↔ n∈twoPoleLabels q) :
    ∃ R, Residual.edges 0 ks=spokes q q+R ∧ boundary R 0 (2*q) ∧
      length 0 ks=q*(2*q)+cost R ∧
      ∃ p : Residual.complete.Walk 0 (2*q), p.IsPath ∧
        (p.edges : Multiset (Sym2 Nat))≤R ∧
        2*q≤cost (p.edges : Multiset (Sym2 Nat)) ∧ cost (p.edges : Multiset (Sym2 Nat))≤cost R := by
  have pos : 0<q := by omega
  obtain ⟨R,eq⟩ := exists_add_of_le (every_spoke pos supp)
  have bal : boundary R 0 (2*q) := by
    intro z
    have h := edges_boundary 0 ks z
    change endpoint 0 ks=0 at closed
    rw [eq,closed,incidence_add] at h
    have par := spokes_parity pos q z
    split_ifs at par h ⊢ <;> omega
  have free (e) (he : e∈R) : ¬e.IsDiag :=
    no_loop 0 ks (eq.symm ▸ Multiset.mem_add.mpr (Or.inr he))
  refine ⟨R,eq,bal,?_,?_⟩
  · rw [←edges_cost,eq,add_cost,spokes_cost le_rfl]
  · simpa only [distance,Nat.zero_sub,Nat.sub_zero,Nat.zero_add] using path_in_residue free bal

end
end HiddenDegree.TwoPoleDegree
