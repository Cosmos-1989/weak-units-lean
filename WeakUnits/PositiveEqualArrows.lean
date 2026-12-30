module
public import WeakUnits.PositiveArrowClasses
public import WeakUnits.LocalizedPathEndpoints
public import WeakUnits.PositivePathDiagram
public import WeakUnits.KanMappingSpaces
public import WeakUnits.DiagramHomotopy
public import WeakUnits.ProductComponents

@[expose] public section

/-! # Equality in the localization is exactly homotopy of positive maps -/
namespace WeakUnits.Theta.Positive.Derived
open Site
open Ordinary (Relative)
open Pasting (HEquiv KanTest)
noncomputable section
variable {C : Cat} {W : Wide C} {P Q R : Space W}
open GlobeTest (endpoint transpose paths)

def station (R : Space W) : Mor R (paths R) :=
  transpose ((R.maps R).constant R.id.plain 1)

theorem returns (R : Space W) (i : Fin 2) : (station R).seq (endpoint R i) = R.id :=
  (GlobeTest.read _ i).trans (congrArg Mor.forget (Pasting.Arc.constant _ i))

theorem endpoints (h : Fibrant R) :
    (all W).embed.map (endpoint R 0) = (all W).embed.map (endpoint R 1) :=
  Relative.same_projection (C := all W) _ _ (station R)
    (fun i => KanTest.of_equiv (GlobeTest.endpoint_weak h 0 i))
      (returns R 0) (returns R 1)

theorem same_arrow (h : Fibrant R) {f g : Mor P R}
    (e : (P.maps R).cls f.plain = (P.maps R).cls g.plain) :
    (all W).embed.map f = (all W).embed.map g := by
  obtain ⟨v,l,r⟩ := Pasting.Families.lift_eq (Fibrant.mapping_kan h P) e
  have a : (transpose v).seq (endpoint R 0) = f :=
    (GlobeTest.read _ 0).trans (congrArg Mor.forget l)
  have b : (transpose v).seq (endpoint R 1) = g :=
    (GlobeTest.read _ 1).trans (congrArg Mor.forget r)
  have p := congrArg (fun k => (all W).loc.mul ((all W).embed.map (transpose v)) k)
    (endpoints h)
  exact (congrArg (all W).embed.map a.symm).trans (((all W).embed.mul _ _).trans
    (p.trans (((all W).embed.mul _ _).symm.trans (congrArg (all W).embed.map b))))

theorem arrow_iff (h : Fibrant R) {f g : Mor P R} :
    (all W).embed.map f = (all W).embed.map g ↔
      (P.maps R).cls f.plain = (P.maps R).cls g.plain :=
  ⟨equal_classes h,same_arrow h⟩

end
end WeakUnits.Theta.Positive.Derived
