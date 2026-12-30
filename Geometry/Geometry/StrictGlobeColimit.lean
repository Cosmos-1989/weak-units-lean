module
public import Geometry.StrictBoundaryAssignment

@[expose] public section

/-! # The strict skeleton as a colimit over whole boundaries -/
namespace WeakUnits.Geometry.Unital.Boundaries
open CategoryTheory Limits
open Theta Theta.Site StrictTower
noncomputable section
variable {V : StrictTower.Cartesian} {n : ℕ} {P : Tests V n}
    {u v z w : (theta n).Obj}
    (h : P.ForFaces u v) (R : P.Shell z) (D : P.Ball z) (S : P.Shell w)
    (d : GlobeFaces (Support.thetaSystem n) z w)

open Rewriting.Computad Sites.FreeAttachment Theta.NerveStep
variable {I : Type} {X Y : Base V}
    (B : P.Ball w) (a : I → Bool → (globe P z ⟶ X))

abbrev attachments (I : Type) : MultispanShape.{0,0} :=
  ⟨I,Option I,fun _ => none,some⟩

def span (m : I → (rim S ⟶ X)) : MultispanIndex (attachments I) (Base V) where
  left _ := rim S
  right j := match j with
    | none => X
    | some _ => globe P w
  fst i := m i
  snd _ := inc h S B

def legs (m : I → (rim S ⟶ X)) (l : X ⟶ Y) (t : I → (globe P w ⟶ Y)) :
    ∀ j, (span h S B m).right j ⟶ Y
  | none => l
  | some i => t i

variable {a} {m : I → (rim S ⟶ X)} {l : X ⟶ Y} {t : I → (globe P w ⟶ Y)}

def join (k : ∀ i, inc h S B ≫ t i = m i ≫ l) : Multicofork (span h S B m) :=
  Multicofork.ofπ _ _ (legs h S B m l t) (fun i => (k i).symm)

variable (r : assigns S d a m) (g : P.Adjoins (X := X.val) (Y := Y.val) d l t a)
include r g in
theorem commutes : ∀ i, inc h S B ≫ t i = m i ≫ l :=
  (condition h S d B r l t).mpr g.sides

include r g in
theorem factor (E : Multicofork (span h S B m)) :
    ∃ q : Y ⟶ E.pt, (∀ j, legs h S B m l t j ≫ q = E.π j) ∧
      ∀ p : Y ⟶ E.pt, (∀ j, legs h S B m l t j ≫ p = E.π j) → p = q := by
  have k := (condition h S d B r (E.π none) (fun i => E.π (some i))).mp
    (fun i => (E.condition i).symm)
  obtain ⟨q,s,p,e⟩ := g.universal (T := E.pt.val) (E.π none) (fun i => E.π (some i)) k
  refine ⟨q,?_,fun b v => e _ (v none) fun i => v (some i)⟩
  rintro (_ | i)
  · exact s
  exact p i

def colimit : IsColimit (join h S B (commutes h S d B r g)) :=
  Multicofork.IsColimit.mk _ (fun E => (factor h S d B r g E).choose)
    (fun E => (factor h S d B r g E).choose_spec.1)
    (fun E => (factor h S d B r g E).choose_spec.2)

end
end WeakUnits.Geometry.Unital.Boundaries
