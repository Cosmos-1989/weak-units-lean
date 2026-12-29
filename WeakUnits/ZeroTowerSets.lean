module
public import WeakUnits.GroundNaturality

@[expose] public section

/-! # A strict correspondence in dimension zero between globular towers and sets -/
namespace WeakUnits.Cells.Native.Globular
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Outer (CompleteSegal)
open Realization (Pointwise)
open Rect.Multi (truncated)
open Labels (ground groundLabel value complete_ground)
open Rezk.Kan
open Ordinary (Relative RelFun)
open Tamsamani.Zero (Bij)
noncomputable section
namespace Ground
variable {A B D : Model 0}

def carrier (A : Model 0) := value A.val.system .unit

def asModel (X : Type) : Model 0 := ⟨Tower.last (objects X 0),True.intro⟩

theorem retract (X : Type) : carrier (asModel X) = X := rfl

theorem object_eq (L : Layer (initial.{0} 0)) : objects (L.X .unit) 0 = L := by
  cases L with
  | mk X op law =>
    have e : (fun _ : PUnit => X .unit) = X := funext fun a => by cases a; rfl
    have ext {U V : Layer (initial.{0} 0)} (h : U.X = V.X) : U = V := by
      rcases U with ⟨Y,u,r⟩
      rcases V with ⟨Z,v,s⟩
      change Y = Z at h
      subst Z
      have w : @u = @v := by
        funext i a b c p
        exact False.elim p
      cases w
      rfl
    exact ext e

theorem section_eq (A : Model 0) : asModel (carrier A) = A := by
  rcases A with ⟨U,u⟩
  cases U with
  | last L =>
    apply Subtype.ext
    exact congrArg Tower.last (object_eq L)

def underlying (f : Arrow A B) : carrier A → carrier B :=
  Tower.onValues f.read .unit

theorem weak (f : Arrow A B) : f.read.DK ↔ Bij (underlying f) := by
  have gen {U V : Globular 0} (p : Tower.Strict (FaceMap.ident (initial 0)) U V) :
      p.DK ↔ Bij (Tower.onValues p .unit) := by
    cases p with
    | last t =>
      exact ⟨fun r => r .unit,fun r => by rintro ⟨⟩; exact r⟩
  exact gen f.read

end Ground
end
end WeakUnits.Cells.Native.Globular
