module
public import WeakUnits.TamFullView

@[expose] public section

/-! # Applying a functorial inner replacement in every outer degree -/

namespace WeakUnits.Tamsamani.Coordinates
open Theta (Cat Pre Transform InjectiveFibrant)
open Theta.Site (object_kan)
open Theta.Positive.Rect (delta)
open Theta.Positive.Rect renaming product → grid
open Pasting (Arrow Simp Map HEquiv SimpIso TrivialFibration KanObject Truncated)
noncomputable section
variable {m n k l r : Nat} {p q s : Shape n} {X Y Z : Space.{0} n}
    {U V W : Pre (grid n)}

open Transfer
open Theta.Positive.Rect.Tuple renaming Points → Pts, fibre → EF, atVertex → nodeAt
open Theta.Positive.Rect.Prolong.Full.InnerIndex (lane laneMap move)
variable {A B : Space.{0} (n+1)} {S T : Pre (grid (n+1))}

open Recursive.Essential (Obj FibreDK Input Diagram fibre_comp fibre_cancel_right)
open Theta.Positive.Rect.Multi (Fold TopHoms Onto OnHoms recognize truncated truncated_iff)

open Recursive.Essential (layerMap)
open Theta.Positive.Row (fibrantModel fibrantMap replace replace_fibrant replace_equiv)
open Theta.Positive.Rect.Multi

/-- The functor and its comparison map are defined on *all* spaces.
Segal, completeness and DK statements are proved separately. -/
structure Completion (n : Nat) where
  obj : Space.{0} n → Pre (grid n)
  map : ∀ {X Y}, Hom X Y → Transform (obj X) (obj Y)
  one : ∀ X, map (Hom.id X) = Transform.id (obj X)
  mul : ∀ {X Y Z} (f : Hom X Y) (g : Hom Y Z),
    map (f.comp g) = (map f).thenMap (map g)
  injective : ∀ X, InjectiveFibrant (obj X)
  η : ∀ X, Hom X (view (obj X))
  natural : ∀ {X Y} (f : Hom X Y), (η X).comp (readMap (map f)) = f.comp (η Y)

namespace Completion

def operator (A : Space.{0} (n+1)) (u : Arrow l m) : Hom (layer A m) (layer A l) where
  app := fun {p k} x => A.res (join (simplex u) (Op.ident p)) (Delta.ident k) x
  nat := by
    intro p q k r b s x
    change A.res _ _ (A.res _ _ x) = A.res _ _ (A.res _ _ x)
    erw [A.comp,A.comp]
    exact congrArg (fun w => A.res (join (simplex u) w) s x)
      ((Op.id_comp b).trans (Op.comp_id b).symm)

theorem operator_one (A : Space.{0} (n+1)) (m) :
    operator A (Arrow.ident m) = Hom.id _ := Hom.ext fun x => A.ident x

theorem operator_mul (A : Space.{0} (n+1)) (u : Arrow l m) (v : Arrow m r) :
    (operator A v).comp (operator A u) = operator A (u.comp v) := by
  apply Hom.ext
  intro p k x
  exact (A.comp (join (simplex u) (Op.ident p)) (join (simplex v) (Op.ident p))
    (Delta.ident k) (Delta.ident k) x).trans
      (congrArg (fun w => A.res (join (simplex (u.comp v)) w) (Delta.ident k) x)
        (Op.id_comp _))

theorem operator_square (f : Hom A B) (u : Arrow l m) :
    (operator A u).comp (layerMap f l) = (layerMap f m).comp (operator B u) :=
  Hom.ext fun x => f.nat _ _ x

variable (R : Completion n)

def levels (A : Space.{0} (n+1)) : Pre (grid (n+1)) where
  obj x := (R.obj (layer A x.1)).obj x.2
  act {x y} f := ((R.map (operator A f.1)).val y.2).thenMap ((R.obj (layer A x.1)).act f.2)
  ident := by
    rintro ⟨m,x⟩ k a
    change ((R.obj (layer A m)).act ((grid n).unit x)).app
      (((R.map (operator A (Arrow.ident m))).val x).app a) = a
    rw [operator_one,R.one]
    exact (R.obj _).ident a
  comp := by
    rintro ⟨l,x⟩ ⟨m,y⟩ ⟨r,z⟩ k ⟨u,f⟩ ⟨v,g⟩ a
    let p := R.map (operator A u)
    let q := R.map (operator A v)
    let D := R.obj (layer A l)
    change (D.act f).app ((p.val y).app (((R.obj (layer A m)).act g).app
      ((q.val z).app a))) = (D.act ((grid n).mul f g)).app
        (((R.map (operator A (u.comp v))).val z).app a)
    erw [p.natural g ((q.val z).app a),D.comp,← operator_mul,R.mul]
    rfl

def levelMap (f : Hom A B) : Transform (R.levels A) (R.levels B) where
  val x := (R.map (layerMap f x.1)).val x.2
  natural := by
    rintro ⟨l,x⟩ ⟨m,y⟩ k ⟨u,g⟩ t
    have e := congrArg R.map (operator_square f u)
    rw [R.mul,R.mul] at e
    exact ((R.map (layerMap f l)).natural g (((R.map (operator A u)).val y).app t)).trans
      (congrArg ((R.obj (layer B l)).act g).app (Theta.SmallObject.apply_eq e t))

theorem levelMap_one (A : Space.{0} (n+1)) :
    R.levelMap (Hom.id A) = Transform.id _ :=
  Transform.ext fun x _ t => Theta.SmallObject.apply_eq (R.one (layer A x.1)) t

theorem levelMap_mul {C : Space.{0} (n+1)} (f : Hom A B) (g : Hom B C) :
    R.levelMap (f.comp g) = (R.levelMap f).thenMap (R.levelMap g) :=
  Transform.ext fun x _ t => Theta.SmallObject.apply_eq (R.mul (layerMap f x.1) (layerMap g x.1)) t

end Completion
end
end WeakUnits.Tamsamani.Coordinates
