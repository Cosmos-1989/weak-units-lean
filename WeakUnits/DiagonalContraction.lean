module
public import WeakUnits.DiagonalPrism

@[expose] public section

/-! # Contraction to ordinary strings after mapping the diagonal into an interval-local target -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
namespace MG
variable {m n k l a b c : Nat} {p q r : Shape 1}
open Axis
open CutMaps.Nerve (ordinal)
open Ordinary (Relative RelFun)
variable {C D : Relative.{1,0}} {Z : Space.{1} 1} {K : Space.{1} 0}

abbrev family (X : Space.{1} 1) (K : Space.{1} 0) := prod X (vert 1 K)

def withParam {X Y : Space.{1} 1} (u : Hom X Y) (K : Space.{1} 0) :
    Hom (family X K) (family Y K) := prodMap u (Hom.id _)

def stretch (C : Relative.{1,0}) (K : Space.{1} 0) (d : Axis) :
    Hom (prod (block hor 1) (family (diag C) K)) (family (diag C) K) where
  app x := (rewire x.2.1 d x.1,x.2.2)
  nat b _ x := Prod.ext (rewire_natural x.2.1 d x.1 b.1) rfl

theorem stretch_path (d : Axis) (w : Intervals Z) (a : Hom (family (diag C) K) Z) :
    Homotopic (endAt ((stretch C K d).comp a) 0) (endAt ((stretch C K d).comp a) 1) := by
  apply change w
  intro x j
  exact ⟨a.app x,congrArg (cls Z)
    (a.nat (show Op edge obj from (Delta.drop 1,())) (Delta.ident 0) x)⟩

theorem diagonal_path (i : Ids C) (w : Intervals Z) (a : Hom (family (diag C) K) Z) :
    Homotopic a ((withParam (diagonal C) K).comp ((withParam (sectionMap i) K).comp a)) :=
  (stretch_path ver w a).symm.trans (stretch_path hor w a)

theorem diagonal_injective (i : Ids C) (w : Intervals Z) {a b : Hom (family (diag C) K) Z}
    (h : Homotopic ((withParam (sectionMap i) K).comp a) ((withParam (sectionMap i) K).comp b)) :
    Homotopic a b :=
  (diagonal_path i w a).trans ((h.pre _).trans (diagonal_path i w b).symm)

abbrev parameters (C : Relative.{1,0}) (K : Space.{1} 0) :=
  prod (diagram (nerve C)) (vert 2 K)

def roots (i : Ids C) (K : Space.{1} 0) :
    Hom (family (ordinary C) K) (layer (parameters C K) 0) :=
  ⟨fun x => (column i x.1 0,x.2),fun _ _ _ => rfl⟩

theorem compat (i : Ids C) (c : Comparison Z) (a : Hom (family (nerve C) K) Z) :
    (withParam (sectionMap i) K).comp (c.across (T := parameters C K) a) =
    (withParam (includeNerve i) K).comp a := by
  have e := congrArg (Hom.comp (roots i K)) (c.start (T := parameters C K) a)
  apply Hom.ext
  intro p k x
  exact (congrArg (fun t => (c.across (T := parameters C K) a).app (column i x.1 _,t))
    (K.ident (p := ()) x.2).symm).trans ((app_eq e x).trans
      (congrArg (fun t => a.app (column i x.1 _,t)) (K.ident (p := ()) x.2)))

end MG

end
end WeakUnits.Rezk.Kan
