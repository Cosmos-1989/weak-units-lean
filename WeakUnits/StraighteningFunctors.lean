module
public import WeakUnits.FamiliesOverSpace
public import WeakUnits.VerticalFibration

@[expose] public section

/-! # Families and their simplicial diagrams of sections as relative functors -/
namespace WeakUnits.Theta.Bisimplex
open Site Pasting
noncomputable section
namespace Total
variable {a b c k l m n : Nat} {X Y Z : Pre delta} {A B E K L S : Simp}

open Ordinary (Relative RelFun)

def sections (M : Bundle S) : Diagram S :=
  ⟨lifts M.map, project M.map,project_injective M.kan,project_cartesian M.kan⟩

def realize (M : Diagram S) : Bundle S :=
  ⟨diag M.space,total M.map,total_fibration M.fibrant M.cartesian⟩

def send {M N : Bundle S} (f : M.Hom N) : (sections M).Hom (sections N) :=
  ⟨liftMap (p := M.map) (r := N.map) f.val (identity S) f.property,rfl⟩

def assembleMap {M N : Diagram S} (f : M.Hom N) : (realize M).Hom (realize N) :=
  ⟨diagMap f.val,congrArg diagMap f.property⟩

theorem sections_iff {M N : Bundle S} (f : M.Hom N) :
    (diagrams S).weak (send f) ↔ (bundles S).weak f := by
  let b := sections M
  let t := sections N
  refine (vertex_criterion (q := b.map) (r := t.map) (send f).val (send f).property
    b.fibrant t.fibrant b.cartesian t.cartesian).trans ?_
  exact forall_congr' fun z => lift_iff (p := M.map) (r := N.map) f.val (identity S) f.property z

theorem realize_iff {M N : Diagram S} (f : M.Hom N) :
    (bundles S).weak (assembleMap f) ↔ (diagrams S).weak f := by
  refine Iff.trans ?_ (vertex_criterion f.val f.property M.fibrant N.fibrant
    M.cartesian N.cartesian).symm
  exact forall_congr' fun z => diag_iff M.fibrant M.cartesian N.fibrant N.cartesian
    f.val (identity S) f.property z

def straighten (S : Simp) : RelFun (bundles S) (diagrams S) where
  obj := sections
  map := send
  one _ := rfl
  mul _ _ := rfl
  weak f := (sections_iff f).mpr

def unstraighten (S : Simp) : RelFun (diagrams S) (bundles S) where
  obj := realize
  map := assembleMap
  one _ := rfl
  mul _ _ := rfl
  weak f := (realize_iff f).mpr

end Total
end
end WeakUnits.Theta.Bisimplex
