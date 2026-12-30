module
public import WeakUnits.ReassembledIsomorphism

@[expose] public section

/-! # Enriched functors preserve products on elements and isomorphism of objects -/
namespace WeakUnits.Cells.Native.Enrichment.Reconstruction
open Theta Theta.Site Theta.Strings Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Cells.Native.Globular.Products (binary first second pair)
open Realization (send Pointwise)
noncomputable section
variable {n : Nat}
open Extraction (enriched category encode)
open ModelFor.RowProduct (width)
open Extraction (onMap revertMap on_revert revert_on)
variable {A B C D : Category n} {M : Model n} {t : (theta n).Obj}
theorem on_products (F : Functor A B) {x y z : A.O}
    (p : At (A.hom x y) t) (q : At (A.hom y z) t) :
    app (F.arr x z) (times A.op p q) =
      times B.op (app (F.arr x y) p) (app (F.arr y z) q) := by
  have e := F.mult (x := x) (y := y) (z := z)
    (first (A.hom x y) (A.hom y z)) (second _ _)
  have d := congrArg (fun f => app f (join p q)) e
  simp only [app_comp,app_pair,fst,snd] at d
  exact d

theorem map_iso (F : Functor A B) {x y : A.O} (e : Extraction.Isomorphic A.op x y) :
    Extraction.Isomorphic B.op (F.obj x) (F.obj y) := by
  obtain ⟨p,q,d,g⟩ := e
  refine ⟨app (F.arr x y) p,app (F.arr y x) q,?_,?_⟩
  · rw [← on_products]
    exact F.unit _ _ d
  · rw [← on_products]
    exact F.unit _ _ g

theorem iso_iff (x y : C.O) :
    Extraction.Isomorphic (again C).op x y ↔ Extraction.Isomorphic C.op x y :=
  ⟨fun e => map_iso (toInput C) (x := x) (y := y) e,
    fun e => map_iso (fromInput C) e⟩

end
end WeakUnits.Cells.Native.Enrichment.Reconstruction
