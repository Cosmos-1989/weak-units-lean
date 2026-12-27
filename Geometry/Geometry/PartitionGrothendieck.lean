module
public import Geometry.ThinCategories

@[expose] public section

/-! # Ordered partition diagrams and the Mathlib Grothendieck construction -/

namespace WeakUnits.Geometry.Subdivision
open CategoryTheory Opposite
open scoped Simplicial
open WeakUnits.CutMaps (Thin)
noncomputable section
variable {I J L : Thin} {m n k : ℕ}

open WeakUnits.Cutting (Ranked)
open WeakUnits.Cutting.Partitions (push push_id push_comp fibre total read)
open WeakUnits.Join (Listed Slots)
variable {E : Type} {B : Thin} (S : Slots E B) (R : E → E → Prop) (h : Listed E)

def family : Obj B ⥤ Cat.{0,0} where
  obj b := Cat.of (Obj (fibre S R b))
  map f := (functor (push S R h (leOfHom f))).toCatHom
  map_id b := congrArg (fun F : Obj (fibre S R b) ⥤ Obj (fibre S R b) => F.toCatHom)
    (functor_ext (F := functor (push S R h (B.refl b))) (G := 𝟭 _) (push_id S R h b))
  map_comp {b _ d} f g := congrArg (fun F : Obj (fibre S R b) ⥤ Obj (fibre S R d) => F.toCatHom)
    (functor_ext (F := functor (push S R h (leOfHom (f ≫ g))))
      (G := functor (push S R h (leOfHom f)) ⋙ functor (push S R h (leOfHom g)))
      fun p => (push_comp S R h _ _ p).symm)

abbrev Assembly := Grothendieck (family S R h)
abbrev Pairs := Obj (total S R h)

theorem groth_ext {X Y : Assembly S R h} (u v : X ⟶ Y) : u = v := by
  refine Grothendieck.ext u v (Subsingleton.elim _ _) ?_
  exact Subsingleton.elim (α := (show Obj (fibre S R Y.base) from
    ((family S R h).map v.base).toFunctor.obj X.fiber) ⟶ (show Obj (fibre S R Y.base) from Y.fiber)) _ _

def assembleObj (x : Pairs S R h) : Assembly S R h := ⟨x.1,x.2⟩

def assembleMap {x y : Pairs S R h} (f : x ⟶ y) :
    assembleObj S R h x ⟶ assembleObj S R h y := by
  have w : ∃ e : B.le x.1 y.1, (fibre S R y.1).le ((push S R h e).app x.2) y.2 :=
    leOfHom f
  exact ⟨homOfLE w.choose,@homOfLE (Obj (fibre S R y.1)) _ _ _ w.choose_spec⟩

def assemble : Pairs S R h ⥤ Assembly S R h where
  obj := assembleObj S R h
  map := assembleMap S R h
  map_id _ := groth_ext S R h _ _
  map_comp _ _ := groth_ext S R h _ _

def dismantle : Assembly S R h ⥤ Pairs S R h where
  obj x := ⟨x.base,x.fiber⟩
  map {x y} f := homOfLE ⟨leOfHom f.base,@leOfHom (Obj (fibre S R y.base)) _ _ _ f.fiber⟩

def pairsIso : IsoCat (Pairs S R h) (Assembly S R h) where
  functor := assemble S R h
  inverse := dismantle S R h
  unit_eq := functor_ext fun _ => rfl
  counit_eq := CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => groth_ext S R h _ _

def base : Pairs S R h ⥤ Obj B where
  obj x := x.1
  map f := homOfLE (show B.le _ _ from (leOfHom f).choose)

theorem over_base :
    (pairsIso S R h).functor ⋙ Grothendieck.forget (family S R h) = base S R h :=
  functor_ext fun _ => rfl

end
end WeakUnits.Geometry.Subdivision
