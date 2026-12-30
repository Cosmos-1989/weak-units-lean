module
public import Geometry.RecursiveShadowHoms

@[expose] public section

/-! # Naturality of the hom quotient and the recursive equivalence criterion -/
namespace WeakUnits.Geometry.Multi.Iteration
open CategoryTheory Opposite
open scoped Simplicial CategoryTheory.Prod
open Tamsamani Tamsamani.Recursive Tamsamani.Recursive.Essential
noncomputable section
variable {n m : ℕ}
open Tamsamani.Transfer CategoryTheory.Limits
open ObjectProperty (homMk)
variable {A B : Rows (n+1)}
variable {C : Type 1} [Category.{0} C]
namespace OrdinaryShadow
open Spine Ends
variable {X Y : Models (n+1)} (f : X ⟶ Y)

theorem origin (U : Space.{0} n) (z : Obj (expand (atZero U))) :
    (includeZero U).app (p := zero n) (k := 0) z = z := by
  change U.res _ (Delta.drop 0) z = _
  rw [← Delta.to_zero (Delta.ident 0)]
  exact U.ident z

theorem represented (x y : shadow X) (z : Obj (expand (hom X x y).obj)) :
    (show Arrow (expand X.obj) x.val y.val from identify X x y (cl _ z)).val =
      label (expand X.obj) (m := 1) z.val :=
  congrArg (fun a : Obj (fibre (expand X.obj) (pair (expand X.obj) x.val y.val)) =>
    label (expand X.obj) (m := 1) a.val) (origin _ z)

theorem naturality (x y : shadow X) (a : (classes n).obj (hom X x y)) :
    identify Y _ _ ((classes n).map (onHom f x y) a) =
      (action f).map (identify X x y a) := by
  obtain ⟨z,rfl⟩ := Quotient.exists_rep a
  apply Subtype.ext
  refine (represented _ _ ((expandMap (onHom f x y).hom).app (p := zero n) (k := 0) z)).trans ?_
  refine Eq.trans ?_ (congrArg (clMap (layerMap (expandMap f.hom) 1)) (represented x y z).symm)
  have e := congrArg (fun a => a.hom) (onHom_fst f x y)
  have u := ConcreteCategory.congr_hom (NatTrans.congr_app e (op (zero n))) z
  exact congrArg (label (expand Y.obj) (m := 1)) u

theorem restriction_iff (t : Tuple (expand X.obj) 1)
    (s : Tuple (expand Y.obj) 1) (e : Ends.image f.hom t = s)
    (g : piece (inner X.property) t ⟶ piece (inner Y.property) s)
    (u : g ≫ includePiece (inner Y.property) s =
      includePiece (inner X.property) t ≫
        (transform (inner X.property) (inner Y.property) f.hom).app (op ⦋1⦌)) :
    maps n g.hom ↔ DK (fibreNat (expandMap f.hom) t) := by
  subst s
  have p : g = restrictMap (inner X.property) (inner Y.property) f.hom t := by
    apply Ends.cancel (inner Y.property) (Ends.image f.hom t)
    rw [Ends.canonical,component,u]
  rw [p]
  exact Ends.detects _ _ _ _

theorem hom_iff (x y : shadow X) :
    maps n (onHom f x y).hom ↔
      DK (fibreNat (expandMap f.hom) (pair (expand X.obj) x.val y.val)) :=
  restriction_iff f _ _ (pair_nat (expandMap f.hom) x.val y.val) _ (onHom_fst f x y)

theorem criterion :
    maps (n+1) f.hom ↔
      (action f).EssSurj ∧ ∀ x y : shadow X, maps n (onHom f x y).hom := by
  rw [equivalences]
  apply and_congr Iff.rfl
  constructor
  · intro h x y
    exact (hom_iff f x y).mpr ((local_iff _ _ _).mp h _)
  intro h x y
  exact (Ends.detects _ _ _ _).mpr ((hom_iff f ⟨x⟩ ⟨y⟩).mp (h _ _))

end OrdinaryShadow
end
end WeakUnits.Geometry.Multi.Iteration
