module
public import WeakUnits.FreelyPaired

@[expose] public section

/-! # Extensionality of strict maps with empty higher layers -/
namespace WeakUnits.Theta.Indexed
open Site Ordinary Bar
open Pasting (Map Simp Arrow PartialMap Sub KanFibration TrivialFibration KanObject HEquiv)
open Pasting.Arc (atEnd)
open Pasting.Fillers (terminate)
noncomputable section
variable {J : Category.{0,0}} {C : Cat} {a b c : J.Obj} {x y z : C.Obj} {m n k : Nat}
variable {L M N : Source J C} {T R S : Target J C} {X : SetPre C} {A : Part X} {Y : Pre C}
open Positive Positive.PureSite
open Cells Cells.Native Cells.Native.FreeSource Cells.Native.Diagram
open Cells.Plane Cells.Plane.Comparison
open Cells.Native.Levels View
variable {A B D : Four.{0}}

namespace Short
variable {O : Type} {E : (objects O).Ends → Type} {G : (PathCode.paths E).Ends → Type}
    {K : (free (PathCode.paths E).next G).Ends → Type}

theorem ext₀ {f g : StrictMap (onObjectsOnly O) A}
    (e₀ : f.obj = g.obj) : f = g := by
  have e₁ : f.one.pack = g.one.pack :=
    Bundle.vacuous (congrArg (fun u => (onObjects u).next) e₀)
  have e₂ : f.two.pack = g.two.pack :=
    Bundle.vacuous (congrArg Step.nextMap e₁)
  have e₃ : f.three.pack = g.three.pack :=
    Bundle.vacuous (congrArg Step.nextMap e₂)
  have e₄ : f.four.pack = g.four.pack :=
    Bundle.vacuous (congrArg Step.nextMap e₃)
  exact StrictMap.ext e₀ e₁ e₂ e₃ e₄

theorem ext₁ {f g : StrictMap (free₁ E) A}
    (e₀ : f.obj = g.obj)
    (e₁ : f.one.pack = g.one.pack) : f = g := by
  have e₂ : f.two.pack = g.two.pack :=
    Bundle.vacuous (congrArg Step.nextMap e₁)
  have e₃ : f.three.pack = g.three.pack :=
    Bundle.vacuous (congrArg Step.nextMap e₂)
  have e₄ : f.four.pack = g.four.pack :=
    Bundle.vacuous (congrArg Step.nextMap e₃)
  exact StrictMap.ext e₀ e₁ e₂ e₃ e₄

theorem ext₂ {f g : StrictMap (free₂ G) A}
    (e₀ : f.obj = g.obj)
    (e₁ : f.one.pack = g.one.pack)
    (e₂ : f.two.pack = g.two.pack) : f = g := by
  have e₃ : f.three.pack = g.three.pack :=
    Bundle.vacuous (congrArg Step.nextMap e₂)
  have e₄ : f.four.pack = g.four.pack :=
    Bundle.vacuous (congrArg Step.nextMap e₃)
  exact StrictMap.ext e₀ e₁ e₂ e₃ e₄

theorem ext₃ {f g : StrictMap (free₃ K) A}
    (e₀ : f.obj = g.obj)
    (e₁ : f.one.pack = g.one.pack)
    (e₂ : f.two.pack = g.two.pack)
    (e₃ : f.three.pack = g.three.pack) : f = g := by
  have e₄ : f.four.pack = g.four.pack :=
    Bundle.vacuous (congrArg Step.nextMap e₃)
  exact StrictMap.ext e₀ e₁ e₂ e₃ e₄

end Short

end
end WeakUnits.Theta.Indexed
