module
public import WeakUnits.RowFamilies

@[expose] public section

/-! # Source evaluation on the components of degenerate edges -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
namespace MG
variable {m n k l a b c : Nat} {p q r : Shape 1}
open CSS (row rowMap spine walking origin)
open Rows (act)
variable {Z : Space.{1} 1} {T : Space.{u} 0}

def units (Z : Space.{1} 1) : Part (layer Z 1) where
  has x := Weak Z (atVertex Z 0 x)
  stable := by
    intro p q k l b s x h
    have e := vertex_res (X := Z) (Op.ident edge) s 0 x
    exact h.move ((same_class x 0 (s.app 0)).trans (congrArg (cls Z)
      (e.trans (Z.ident _)).symm))

theorem units_closed (Z : Space.{1} 1) : Closed (units Z) := by
  intro p k l s x h
  have e := vertex_res (X := Z) (Op.ident edge) s 0 x
  exact h.move ((congrArg (cls Z) (e.trans (Z.ident _))).trans (same_class x _ 0))

theorem units_iff {x : Z.pt edge 0} : (units Z).has (p := ()) x ↔ Weak Z x := by
  have e : atVertex Z 0 x = x := by
    unfold atVertex
    rw [show Delta.point (0 : Fin 1) = Delta.ident 0 from Delta.ext fun _ => by omega]
    exact Z.ident _
  exact congrArg (Weak Z) e |>.to_iff

def source (Z : Space.{1} 1) : Hom (units Z).obj (layer Z 0) :=
  (incl (units Z)).comp (act Z (Delta.point 0))

def Saturated (Z : Space.{1} 1) := Trivial (source Z)

theorem degenerate (Z : Space.{1} 1) : Lands (units Z) (act Z (Delta.drop 1)) := by
  intro p k x
  have t := vertex_res (X := Z) (op (Delta.drop 1)) (Delta.ident k) 0 x
  exact ⟨_,congrArg (cls Z) t⟩

def idArrow (Z : Space.{1} 1) := land _ (degenerate Z)

theorem id_source (Z : Space.{1} 1) :
    (idArrow Z).comp (source Z) = Hom.id _ := by
  apply Hom.ext
  intro p k x
  have e := Rows.act_comp Z (Delta.point (0 : Fin 2)) (Delta.drop 1) x
  rw [show (Delta.point (0 : Fin 2)).comp (Delta.drop 1) = Delta.ident 0 from
    Delta.ext fun _ => by omega] at e
  exact e.trans (Rows.act_id x)

theorem Saturated.deform (h : Saturated Z) (a : Hom T (layer Z 1)) (v : Lands (units Z) a) :
    Homotopic a ((land a v).comp ((source Z).comp (act Z (Delta.drop 1)))) := by
  have t : Homotopic (Hom.id (units Z).obj) ((source Z).comp (idArrow Z)) := by
    apply Invertible.reflect (Trivial.invertible h)
    have e := congrArg (Hom.comp (source Z)) (id_source Z)
    exact (congrArg (Homotopic (source Z)) e.symm).mp (.refl _)
  exact (t.pre (land a v)).post (incl _)

end MG

end
end WeakUnits.Rezk.Kan
