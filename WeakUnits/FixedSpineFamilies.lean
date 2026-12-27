module
public import WeakUnits.SpineValues

@[expose] public section

/-! # Gluing families of edges along the horizontal spine over a tuple -/

namespace WeakUnits.Rezk.Kan.MG
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
namespace FixedSpine
open CSS (row rowMap spine)
open Rows (act)
variable {X Y : Space.{1} 1} {T : Space.{1} 0} {a : Tuple X m} {d : Delta n m}

def underlying (a : Tuple X m) : Hom (fibre X a) (layer X m) :=
  ⟨Subtype.val,fun _ _ _ => rfl⟩

def glue (g : Hom T (edges a)) : Hom (prod (spine m).obj (vert 1 T)) X where
  app t := value (g.app t.2) t.1.val t.1.property
  nat := by
    intro p q k l b s t
    exact (congrArg (fun z => value z (b.1.comp t.1.val)
      ((show Short t.1.val from t.1.property).pre b.1)) (g.nat () s t.2)).trans
        (value_natural (g.app t.2) t.1.property b.1 s)

theorem square (g : Hom T (fibre X a)) :
    (g.comp (underlying a)).comp ((element X m).comp (restrict (incl (spine m)) X)) =
      enclose (glue (g.comp (segalMap a))) := by
  refine (as_spine _).symm.trans (congrArg enclose (Hom.ext ?_))
  intro p k t
  exact (value_segal (g.app t.2) (d := t.1.val) t.1.property).symm

theorem represents (g : Hom T (edges a)) (u : Hom T (layer X m))
    (e : (u.comp (element X m)).comp (restrict (incl (spine m)) X) = enclose (glue g))
    (t : T.pt () k) (h : Short d) :
    eval X d (u.app t) = value (g.app t) d h := by
  have eq : restrictSpine u = glue g :=
    (unpack_enclose _).symm.trans ((congrArg Rezk.Kan.unpack ((as_spine u).trans e)).trans
      (unpack_enclose _))
  exact app_eq eq (p := key n) (⟨d,h⟩,t)

theorem over (g : Hom T (edges a)) (u : Hom T (layer X m))
    (e : (u.comp (element X m)).comp (restrict (incl (spine m)) X) = enclose (glue g))
    (t : T.pt () k) : Tamsamani.Over (n := 0) X a (p := ()) (k := k) (u.app t) := by
  intro i
  have h : Short (Delta.point i) := fun _ _ => Nat.le_succ _
  refine (represents g u e t h).trans (((spec _ h).point (fun _ => rfl)).trans ?_)
  exact congrArg (fun b : Delta 0 0 => X.res (op b) (Delta.drop k) (a i))
    (Delta.to_zero (Delta.ident 0)).symm

theorem at_edge (g : Hom T (edges a)) (u : Hom T (layer X m))
    (e : (u.comp (element X m)).comp (restrict (incl (spine m)) X) = enclose (glue g))
    (t : T.pt () k) (i : Fin m) :
    eval X (spineEdge i) (u.app t) = (g.app t i).val :=
  (represents g u e t (short_edge i)).trans
    (((spec _ (short_edge i)).edge i (Delta.ident 1) rfl).trans (X.ident _))

end FixedSpine
end
end WeakUnits.Rezk.Kan.MG
