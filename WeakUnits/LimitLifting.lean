module
public import WeakUnits.EndLifting

@[expose] public section

/-! # Relative extension for Bousfield–Kan homotopy limits of contravariant diagrams -/
namespace WeakUnits.Bar
open Ordinary Pasting
variable {J K L : Category.{0,0}} {m n k : Nat}

open Theta.Site (simplexMap)
variable {X Y Z : Simp} {P Q R : Diagram J}

namespace Diagram

def firstOnly (P : Diagram J) : Bifunctor J where
  obj a _ := P.obj a
  res f _ := P.res f
  unit := P.unit
  comp f _ g _ := P.comp f g

def asEnd (P : Diagram J) : SimpIso P.limit P.firstOnly.hoend where
  to :=
    { app := fun a => ⟨fun p t _ => a.val p t,fun u p t _ => a.natural u p t⟩
      natural := fun _ _ => rfl }
  inv :=
    { app := fun a => ⟨fun p t => a.val p t trivial,fun u p t => a.natural u p t trivial⟩
      natural := fun _ _ => rfl }
  left _ := rfl
  right _ := rfl

structure NatMap (P Q : Diagram J) where
  val : ∀ a, Map (P.obj a) (Q.obj a)
  natural : ∀ {a b n} (f : J.Hom a b) (x : (P.obj b).obj n),
    (val a).app ((P.res f).app x) = (Q.res f).app ((val b).app x)

namespace NatMap
variable (f : NatMap P Q)

def firstOnly : Bifunctor.NatMap P.firstOnly Q.firstOnly :=
  ⟨fun x _ => f.val x,fun i _ t => f.natural i t⟩

def onLimit : Map P.limit Q.limit :=
  (P.asEnd.to.thenMap f.firstOnly.induce).thenMap Q.asEnd.inv

theorem trivial (h : ∀ x, TrivialFibration (f.val x)) : TrivialFibration f.onLimit :=
  TrivialFibration.seq (TrivialFibration.seq P.asEnd.trivial
    (Bifunctor.NatMap.trivial (f := f.firstOnly) (fun a _ => h a))) Q.asEnd.symm.trivial

theorem kan_seq {f : Map X Y} {g : Map Y Z} (a : KanFibration f) (b : KanFibration g) :
    KanFibration (f.thenMap g) := by
  intro K U V i w p q e
  obtain ⟨t,l,r⟩ := b i w (p.post f) q e
  obtain ⟨s,u,v⟩ := a i w p t l.symm
  exact ⟨s,u,(congrArg (fun m => PartialMap.post m g) v).trans r⟩

theorem kan (h : ∀ x, KanFibration (f.val x)) : KanFibration f.onLimit :=
  kan_seq (kan_seq (TrivialFibration.kan P.asEnd.trivial)
    (Bifunctor.NatMap.kan (f := f.firstOnly) (fun a _ => h a)))
    (TrivialFibration.kan Q.asEnd.symm.trivial)

end NatMap
end Diagram
end WeakUnits.Bar
