module
public import WeakUnits.MappingPathLifts
public import WeakUnits.LimitLifting

@[expose] public section

/-! # Homotopy invariance of ends and limits of diagrams of Kan complexes -/
namespace WeakUnits.Bar
open Ordinary Pasting
variable {J K L : Category.{0,0}} {m n k : Nat}

open Theta.Site (simplexMap)
variable {X Y Z : Simp} {P Q R : Diagram J}

open Pasting.Skeleta
variable {A B G : Simp} {U V : Sub X}

namespace Bifunctor
variable {E F G : Bifunctor J}

namespace NatMap
variable (f : NatMap E F)

def paths : Bifunctor J where
  obj a b := MappingPath.obj (f.val a b)
  res i j := MappingPath.induced (E.res i j) (F.res i j) (fun x => (f.natural i j x).symm)
  unit _ := MappingPath.Datum.ext (E.unit _) (Map.ext fun _ => F.unit _)
  comp u v i j t := MappingPath.Datum.ext (E.comp u v i j t.source) (Map.ext fun _ => F.comp u v i j _)

def source : NatMap f.paths E :=
  ⟨fun a b => MappingPath.first (f.val a b),fun _ _ _ => rfl⟩

def target : NatMap f.paths F :=
  ⟨fun a b => MappingPath.last (f.val a b),fun _ _ _ => rfl⟩

def constant : NatMap E f.paths :=
  ⟨fun a b => MappingPath.sectionMap (f.val a b),fun i j t =>
    (MappingPath.natural _ _ (fun x => (f.natural i j x).symm) t).symm⟩

theorem factors : f.constant.induce.thenMap f.target.induce = f.induce :=
  Map.ext fun b => Family.ext fun p v h =>
    congrArg (fun z => Map.app z (b.val p v h)) (MappingPath.factored (f.on p))

theorem equiv (e : ∀ x y, KanObject (E.obj x y)) (k : ∀ x y, KanObject (F.obj x y))
    (l : ∀ x y, HEquiv (f.val x y)) : HEquiv f.induce := by
  have p : HEquiv f.source.induce :=
    .of_trivial (NatMap.trivial (fun a b => MappingPath.trivial _ (k a b)))
  have a : HEquiv f.constant.induce :=
    HEquiv.cancel_right p (show HEquiv (identity E.hoend) from ⟨identity _,.refl _,.refl _⟩)
  rw [← f.factors]
  exact a.comp (.of_trivial (NatMap.trivial
    (fun x y => MappingPath.end_trivial (e x y) (k x y) (l x y))))

end NatMap
end Bifunctor

theorem Diagram.NatMap.equiv (p : Diagram.NatMap P Q) (e : ∀ x, KanObject (P.obj x))
    (k : ∀ x, KanObject (Q.obj x)) (h : ∀ x, HEquiv (p.val x)) : HEquiv p.onLimit :=
  ((HEquiv.of_iso P.asEnd).comp (p.firstOnly.equiv (fun x _ => e x)
    (fun x _ => k x) (fun x _ => h x))).comp (.of_iso Q.asEnd.symm)

end WeakUnits.Bar
