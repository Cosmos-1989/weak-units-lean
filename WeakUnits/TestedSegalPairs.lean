module
public import WeakUnits.ArbitraryDiagramLocalization

@[expose] public section

/-! # Compatibility of strict comparison lifts under composition -/
namespace WeakUnits.Rezk.Kan.MG.Universal
open Tamsamani Transfer
open Ordinary (Relative RelFun DiagramInverses)
noncomputable section
variable {C D : Relative.{1,0}} {A B Z : Space.{1} 1}
    {i : Hom (ordinary C) A} {j : Hom (ordinary D) B}
    {F : RelFun C D} {G : RelFun D C}

/-- Both functors are prescribed before localization. -/
structure LiftPair (F : RelFun C D) (G : RelFun D C)
    (i : Hom (ordinary C) A) (j : Hom (ordinary D) B) where
  f : Hom A B
  g : Hom B A
  left : i.comp f = (onOrdinary F).comp j
  right : j.comp g = (onOrdinary G).comp i
  unit : Homotopic (Hom.id A) (f.comp g)
  counit : Homotopic (Hom.id B) (g.comp f)

theorem lift_pair (h : DiagramInverses F G)
    (u : Localizes i) (v : Localizes j) :
    Nonempty (LiftPair F G i j) := by
  obtain ⟨f,g,p,q,r,s⟩ := (comparison h u v).1
  exact ⟨⟨f,g,p,q,r,s⟩⟩

variable {E : Relative.{1,0}} {k : Hom (ordinary E) Z}
    {H : RelFun D E} {K : RelFun E D}

def LiftPair.comp (l : LiftPair F G i j) (r : LiftPair H K j k) :
    LiftPair (F.follow H) (K.follow G) i k where
  f := l.f.comp r.f
  g := r.g.comp l.g
  left := (congrArg (fun a => a.comp r.f) l.left).trans (congrArg (Hom.comp (onOrdinary F)) r.left)
  right := (congrArg (fun a => a.comp l.g) r.right).trans (congrArg (Hom.comp (onOrdinary K)) l.right)
  unit := l.unit.trans ((r.unit.pre l.f).post l.g)
  counit := r.counit.trans ((l.counit.pre r.g).post r.f)

theorem LiftPair.agreement (l m : LiftPair F G i j) (u : Localizes i) (v : Localizes j) :
    Homotopic l.f m.f ∧ Homotopic l.g m.g := by
  constructor
  · apply u.presents.reflect v.presents.complete
    rw [l.left,m.left]
    exact .refl _
  apply v.presents.reflect u.presents.complete
  rw [l.right,m.right]
  exact .refl _

end
end WeakUnits.Rezk.Kan.MG.Universal
