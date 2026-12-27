module
public import WeakUnits.DiagonalTransfer

@[expose] public section

/-! # The comparison fixes the restriction to strings of length zero -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
namespace MG
variable {m n k l a b c : Nat} {p q r : Shape 1}
open Axis
variable {Z : Space.{1} 1} {T : Space.{u} 2}

def repeatZero (T : Space.{u} 2) : Hom (fixed (layer T 0)) T where
  app {p k} x := T.res (join (Delta.drop p.1) (Op.ident p.2)) (Delta.ident k) x
  nat := by
    intro p q k l i s x
    exact (T.comp (join (Delta.drop p.1) (Op.ident p.2)) (join (Delta.ident 0) i.2)
      (Delta.ident k) s x).trans (T.comp i (join (Delta.drop q.1) (Op.ident q.2)) s (Delta.ident l) x).symm

def start (d : Axis) (T : Space.{u} 2) : Hom (layer T 0) (face d T) :=
  faceMap d (repeatZero T)

def fixedMap {A : Space.{u} 1} {B : Space.{v} 1} (f : Hom A B) : Hom (fixed A) (fixed B) :=
  ⟨fun x => f.app x, fun b s x => f.nat b.2 s x⟩

theorem extend_start (d : Axis) (a : Hom (face d T) Z) :
    (repeatZero T).comp (extend d a) = (fixedMap ((start d T).comp a)).comp (insert d Z) := by
  apply Hom.ext
  intro p k x
  apply Hom.ext
  intro q l y
  refine Eq.trans ?_ (a.nat y.2.1 y.2.2 _)
  exact congrArg a.app ((T.comp (join y.1 y.2.1) (join (Delta.drop p.1) (Op.ident p.2))
    y.2.2 (Delta.ident k) x).trans
    (T.comp (join (pick d y.2.1 y.2.2) y.2.1)
      (join (Delta.drop _) (Op.ident p.2)) y.2.2 (Delta.ident k) x).symm)

theorem Comparison.start (c : Comparison Z) (a : Hom (face ver T) Z) :
    (MG.start hor T).comp (c.across a) = (MG.start ver T).comp a := by
  have e : (repeatZero T).comp (extend hor (c.across a)) =
      (fixedMap ((MG.start ver T).comp a)).comp (insert hor Z) := by
    unfold across
    rw [extend_reduce]
    exact (congrArg (fun u => (Hom.comp u c.hom).comp (incl (arrows Z))) (extend_start ver a)).trans
      (congrArg (fun u => ((fixedMap ((MG.start ver T).comp a)).comp u).comp (incl (arrows Z))) c.eq)
  rw [extend_start] at e
  apply Hom.ext
  intro p k x
  exact mono hor Z (cons 0 p) k (app_eq e (p := cons 0 p) x)

end MG

end
end WeakUnits.Rezk.Kan
