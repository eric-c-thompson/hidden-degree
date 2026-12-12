import HiddenDegree.RoutingUpper
import HiddenDegree.PolynomialConsequences

/-! Directed edge classes for the generalized rural postman interpretation.
A feasible route is specified by its actual arcs, their incidence constraints
and the class of each required sum. Regular emissions are free loops. -/
namespace HiddenDegree.ArcCover
open Walk MidpointGraphs CollapseComparison PolynomialConsequences PolynomialBounds PolynomialFibers
noncomputable section

abbrev Arc := Nat × Nat
def label (e : Arc) := e.1+e.2
def price (e : Arc) := distance e.1 e.2
def allowed (A : List Nat) (e : Arc) : Prop :=
  e.1∈vertices A ∧ e.2∈vertices A ∧ label e∈A

theorem antidiagonal {x y u v : Nat} (h : x+y=u+v) : label (x,y)=label (u,v) := h

theorem directions (A : List Nat) (x y : vertices A) :
    allowed A (x.val,y.val) ↔ x=y ∨ (reachableGraph A).Adj x y := by
  change (x.val∈vertices A ∧ y.val∈vertices A ∧ x.val+y.val∈A) ↔ x=y ∨ (x≠y ∧ x.val+y.val∈A)
  by_cases h : x=y
  · subst y
    have mem := (mem_vertices.mp x.property).formal
    simp [x.property,←two_mul,mem]
  · simp [h,x.property,y.property]

theorem reverse_arc (A : List Nat) (x y : Nat) :
    (allowed A (x,y) ↔ allowed A (y,x)) ∧ price (x,y)=price (y,x) ∧
      label (x,y)=label (y,x) := by
  simp only [allowed,label,price,distance]
  rw [Nat.add_comm x y,Nat.add_comm (x-y)]
  tauto

theorem free_loop {A : List Nat} {x : Nat} (h : x∈vertices A) :
    allowed A (x,x) ∧ label (x,x)=2*x ∧ price (x,x)=0 := by
  have hx := (mem_vertices.mp h).formal
  simp [allowed,label,price,distance,h,←two_mul,hx]

def route (A : List Nat) : Nat → List Arc → Nat → Prop
  | x,[],y => x=y
  | x,e::es,y => e.1=x ∧ allowed A e ∧ route A e.2 es y

def covers (A : List Nat) (es : List Arc) := ∀ n∈A,n∈es.map label
def postmanCosts (A : List Nat) : Set Nat :=
  {d | ∃ es, route A 0 es 0 ∧ covers A es ∧ 1+(es.map price).sum=d}

def encode : Nat → List Nat → List Arc
  | a,[] => [(a,a)]
  | a,b::xs => (a,a)::(a,b)::encode b xs

theorem encode_cost (a : Nat) (xs : List Nat) :
    ((encode a xs).map price).sum=length a xs := by
  induction xs generalizing a with
  | nil => simp [encode,price,distance,length]
  | cons b xs ih =>
    simp only [encode,List.map_cons,List.sum_cons,ih,length]
    simp [price,distance]

theorem encode_labels (a : Nat) (xs : List Nat) :
    (encode a xs).map label=emissions 0 a xs := by
  induction xs generalizing a with
  | nil => simp [encode,label,emissions,two_mul]
  | cons b xs ih =>
    simp only [encode,List.map_cons,ih,emissions]
    simp [label,two_mul]

theorem encode_route {A : List Nat} {a : Nat} (xs : List Nat) (start : Reaches A 0 a)
    (ok : Valid A a xs) : route A a (encode a xs) (endpoint a xs) := by
  induction xs generalizing a with
  | nil => exact ⟨rfl,(free_loop (mem_vertices.mpr start)).1,rfl⟩
  | cons b xs ih =>
    have reach := walk_vertices_reachable (b::xs) start ok b (by simp)
    have arc : allowed A (a,b) :=
      ⟨mem_vertices.mpr start,mem_vertices.mpr reach,ok (a+b) (by simp [emissions])⟩
    exact ⟨rfl,(free_loop (mem_vertices.mpr start)).1,rfl,arc,
      ih reach (fun n h => ok n (by simp [emissions,h]))⟩

theorem decode_route {A : List Nat} {a b : Nat} {es : List Arc} (r : route A a es b)
    (start : a∈vertices A) :
    endpoint a (es.map Prod.snd)=b ∧ length a (es.map Prod.snd)=(es.map price).sum ∧
      Valid A a (es.map Prod.snd) ∧ ∀ n∈es.map label,n∈emissions 0 a (es.map Prod.snd) := by
  induction es generalizing a with
  | nil =>
    refine ⟨r,rfl,?_,by simp⟩
    intro n hn
    simp [emissions] at hn
    exact hn.symm ▸ (mem_vertices.mp start).formal
  | cons e es ih =>
    obtain ⟨rfl,arc,tail⟩ := r
    obtain ⟨ep,len,valid,hit⟩ := ih tail arc.2.1
    refine ⟨ep,?_,?_,?_⟩
    · simp [length,len,price]
    · intro n hn
      simp only [List.map_cons,emissions,Nat.zero_add,List.mem_cons] at hn
      rcases hn with rfl|rfl|h
      · exact (mem_vertices.mp start).formal
      · exact arc.2.2
      · exact valid n h
    · intro n hn
      rcases List.mem_cons.mp hn with rfl|h
      · simp [emissions,label]
      · simp [emissions,hit n h]

theorem cost_sets_equal {A : List Nat} (zero : 0∈A) :
    postmanCosts A=walkCosts A := by
  ext d
  constructor
  · rintro ⟨es,r,cover,cost⟩
    obtain ⟨ep,len,valid,hit⟩ := decode_route r (mem_vertices.mpr (.refl zero))
    exact ⟨es.map Prod.snd,ep,by rw [len,cost],fun n => ⟨valid n,fun h => hit n (cover n h)⟩⟩
  · rintro ⟨xs,ep,cost,supp⟩
    have route_ok := encode_route xs (show Reaches A 0 0 from .refl zero) (fun n => (supp n).mp)
    change endpoint 0 xs=0 at ep
    rw [ep] at route_ok
    refine ⟨encode 0 xs,route_ok,?_,by rw [encode_cost,cost]⟩
    intro n h
    rw [encode_labels]
    exact (supp n).mpr h

theorem postman_minimum {A : List Nat} (h : OddWalkRealizable A) :
    minimumDegree (actualOddLabels A) (odd_spectrum_realizable h)=sInf (postmanCosts A) := by
  rw [cost_sets_equal ((root_component_criterion _).mp h).1,odd_minimum_degree h]
  rfl

end
end HiddenDegree.ArcCover
