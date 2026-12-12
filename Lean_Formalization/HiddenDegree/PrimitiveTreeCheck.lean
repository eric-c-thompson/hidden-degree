import HiddenDegree.PrimitiveCertificateTree

namespace HiddenDegree.PrimitiveCertificateTree
open Walk FigureTwo

/-- The source stores each edge with its smaller endpoint first.
This bijection counts actual undirected edges without enumerating all
unordered pairs in the complete graph on the vertices. -/
private def ends {q : Nat} (e : ↥(edges q)) : ↥(nodes q) × ↥(nodes q) :=
  (⟨e.val.1, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,e.property,rfl⟩)⟩,
   ⟨e.val.2, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,e.property,rfl⟩)⟩)

private def edgeOf {q : Nat} (ordered : ∀ e∈edges q,e.1<e.2) (e : ↥(edges q)) :
    (graph q).edgeSet :=
  ⟨Sym2.mk (ends e),show (graph q).Adj (ends e).1 (ends e).2 from
    ⟨fun eq => (ordered _ e.property).ne (congrArg Subtype.val eq),Or.inl e.property⟩⟩

theorem edge_count {q : Nat} (ordered : ∀ e∈edges q,e.1<e.2) :
    Fintype.card (graph q).edgeSet=(edges q).card := by
  classical
  have inj : Function.Injective (edgeOf ordered) := by
    intro a b eq
    have h : Sym2.mk (ends a)=Sym2.mk (ends b) := congrArg Subtype.val eq
    rcases Sym2.mk_eq_mk_iff.mp h with same|swap
    · exact Subtype.ext (congrArg (fun p : ↥(nodes q) × ↥(nodes q) => (p.1.val,p.2.val)) same)
    · have x : a.val.1=b.val.2 := congrArg (fun p : ↥(nodes q) × ↥(nodes q) => p.1.val) swap
      have y : a.val.2=b.val.1 := congrArg (fun p : ↥(nodes q) × ↥(nodes q) => p.2.val) swap
      have := ordered _ a.property; have := ordered _ b.property
      omega
  have onto : Function.Surjective (edgeOf ordered) := by
    rintro ⟨e,mem⟩
    obtain ⟨⟨x,y⟩,rfl⟩ := Sym2.mk_surjective e
    change (graph q).Adj x y at mem
    rcases mem.2 with xy|yx
    · refine ⟨⟨_,xy⟩,Subtype.ext ?_⟩
      rfl
    · refine ⟨⟨_,yx⟩,Subtype.ext ?_⟩
      exact Sym2.mk_eq_mk_iff.mpr (Or.inr rfl)
  rw [←Fintype.card_congr (Equiv.ofBijective _ ⟨inj,onto⟩),Fintype.card_coe]

def listChecks (q : Nat) :=
  0∈nodes q ∧ (∀ y∈nodes q,y≠0 → ∃ x∈nodes q,x<y ∧ (x,y)∈edges q) ∧
  ((∀ e∈edges q,e.1<e.2) ∧ (edges q).card+1=(nodes q).card) ∧
  emitted q=(enlarged q).toFinset ∧ cost q≤40*(2*q)+64

instance (q) : Decidable (listChecks q) := by unfold listChecks; infer_instance

theorem checks_of_list {q} (h : listChecks q) : Checks q :=
  ⟨h.1,h.2.1,by rw [edge_count h.2.2.1.1]; exact h.2.2.1.2,h.2.2.2⟩

end HiddenDegree.PrimitiveCertificateTree
