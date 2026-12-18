module
public import WeakUnits.ProductFillers

@[expose] public section

/-! # Successive endpoints in products of relative diagrams -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Boundary
noncomputable section
open Pasting (PartialMap)
variable {Z : Simp}

open Pasting (KanFibration KanObject TrivialFibration HEquiv Sub)
variable {I : Type} {R : I → Simp} {T : I → Pre C} {A : Boundary (restrict W X) Z}
    {B : ∀ i, Boundary (restrict W (T i)) (R i)} {S : Support C}

namespace Pack

open Outer
variable {X : Pre (wreath C)} {T : I → Pre (wreath C)}
    {A : Boundary (restrict W.step X) Z}
    {B : ∀ i, Boundary (restrict W.step (T i)) (R i)}
    (p : Pack A B)

def pairMap (i : I) : Map A.ends (B i).ends where
  app t := ⟨(p.key i).app t.key,((p.proj i).val (pt C)).app t.left,
    ((p.proj i).val (pt C)).app t.right,
    (p.over i _).trans (congrArg (p.key i).app t.atLeft),
    (p.over i _).trans (congrArg (p.key i).app t.atRight)⟩
  natural u _ := Pair.ext (((p.proj i).val (pt C)).natural u _)
    (((p.proj i).val (pt C)).natural u _)

def next (d : ∀ i, Good (B i) S.wreathSystem) :
    Pack (X := under X) (T := fun i => under (T i)) A.suspended
      (fun i => (B i).suspended) where
  proj i := Transport.underMap (p.proj i)
  key := p.pairMap
  fixed := (p.good d).next.allMaps
  over i := fun {x _} t => Pair.ext ((p.proj i).natural (Strings.source x) t).symm
    ((p.proj i).natural (target x) t).symm
  ext h u := p.ext (congrArg Pair.key h) u
  assemble := by
    intro x n z t k
    obtain ⟨a,h,l⟩ := p.assemble (x := susp x) z.key t (fun i => congrArg Pair.key (k i))
    refine ⟨a,Pair.ext (p.ext ?_ (fun i => ?_)) (p.ext ?_ (fun i => ?_)),l⟩
    · exact (p.fixed (Strings.source x) a).trans (h.trans z.atLeft.symm)
    · exact ((p.proj i).natural (Strings.source x) _).trans
        ((congrArg ((T i).act (Strings.source x)).app (l i)).trans (congrArg Pair.left (k i)))
    · exact (p.fixed (target x) a).trans (h.trans z.atRight.symm)
    exact ((p.proj i).natural (target x) _).trans
      ((congrArg ((T i).act (target x)).app (l i)).trans (congrArg Pair.right (k i)))
end Pack
end
end Boundary
end Positive
end WeakUnits.Theta
