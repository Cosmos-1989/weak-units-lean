module
public import WeakUnits.TupleFrame

@[expose] public section

/-! # Fibrations induce fibrations on strict tuple fibres in every horizontal degree -/

namespace WeakUnits.Rezk.Kan.TupleFrame
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
variable {A : Space.{1} n} {X Y : Space.{1} (n+1)} {f : Hom X Y} {a : Tuple X m}

theorem tensor_box (h : FibreMap f) (m : Nat) (U : Part A) (i : Fin 2) :
    Lift (Transfer.box m (tube U i)) f := by
  intro g b e
  let t : Hom (tube (Transfer.box m U) i).obj (Transfer.box m (tube U i)).obj :=
    { app := fun x => ⟨(x.val.2.1,x.val.1,x.val.2.2),by
        rcases x.property with (j|j)|j
        · exact .inl (.inl j)
        · exact .inr j
        exact .inl (.inr j)⟩
      nat := fun _ _ _ => rfl }
  let u : Hom (cylinder (tensor m A)) (tensor m (cylinder A)) :=
    ⟨fun x => (x.2.1,x.1,x.2.2),fun _ _ _ => rfl⟩
  let v : Hom (tensor m (cylinder A)) (cylinder (tensor m A)) :=
    ⟨fun x => (x.2.1,x.1,x.2.2),fun _ _ _ => rfl⟩
  obtain ⟨w,l,r⟩ := h.large (Transfer.box m U) i (t.comp g) (u.comp b) (congrArg (Hom.comp t) e)
  refine ⟨v.comp w,Hom.ext ?_,congrArg (Hom.comp v) r⟩
  intro p k x
  have j : (tube (Transfer.box m U) i).has (v.app x.val) := by
    rcases x.property with (d|d)|d
    · exact .inl (.inl d)
    · exact .inr d
    exact .inl (.inr d)
  exact app_eq l ⟨_,j⟩

theorem lift_tuple (a : Tuple X m) (U : Part A) (d : Lift (Transfer.box m U) f) :
    Lift U (fibreNat f a) := by
  intro g b e
  obtain ⟨w,l,r⟩ := d (partialMap g) (Transfer.transpose b)
    (Hom.ext (Transfer.commutes g f b (fun x => app_eq e x)))
  have over {p k} (x : A.pt p k) :
      Tamsamani.Over X a (w.app (p := cons m p) (k := k) (Delta.ident m,x)) := by
    intro i
    refine (w.nat (join (Delta.point i) (Op.ident p)) (Delta.ident k) (Delta.ident m,x)).symm.trans ?_
    have hc : Transfer.Const (Delta.point i) := fun _ => rfl
    let t : (Transfer.box m U).obj.pt (cons 0 p) k := ⟨(Delta.point i,x),Or.inr hc⟩
    refine (congrArg (fun y => w.app (p := cons 0 p) (k := k) (Delta.point i,y)) (A.ident x)).trans ?_
    rw [Delta.to_zero (Delta.ident 0)]
    exact (app_eq l t).trans (patch_const g x hc)
  let z : Hom A (fibre X a) :=
    ⟨fun x => ⟨_,over x⟩,fun b s x => Subtype.ext (w.nat (join (Delta.ident m) b) s (Delta.ident m,x))⟩
  refine ⟨z,Hom.ext ?_,Hom.ext ?_⟩
  · intro p k x
    let t : (Transfer.box m U).obj.pt (cons m p) k := ⟨(Delta.ident m,x.val),Or.inl x.property⟩
    exact Subtype.ext ((app_eq l t).trans
      ((patch_in g _ _ x.property).trans (X.ident (g.app x).val)))
  intro p k x
  exact Subtype.ext ((app_eq r (p := cons m p) (Delta.ident m,x)).trans (Y.ident (b.app x).val))

theorem fibre_tuple (d : FibreMap f) (a : Tuple X m) : FibreMap (fibreNat f a) := by
  rintro _ ⟨T,U,i,rfl⟩
  exact shrinkTube U i (lift_tuple a _ (tensor_box d _ _ _))

end
end WeakUnits.Rezk.Kan.TupleFrame
