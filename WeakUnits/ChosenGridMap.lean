module
public import WeakUnits.HigherMorphism
public import WeakUnits.PositiveAmbient

@[expose] public section

/-! # Mapping a positive diagram by mapping each vertex and each selected column -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d} {T : Signature C d}
    {f : FaceMap S T} {i j : Fin 4} {a b c : B}
noncomputable section

namespace Family
def Mark.embedding {F : Family S n} {U : Layer S} (M : Mark F U) :
    Step (FaceMap.ident S) U F.vertices :=
  ⟨fun _ => M.val,fun e => M.mul e⟩

namespace Morphism
variable {F : Family S n} {G : Family T n}

def Carries (m : Morphism f F G) (P : Grids F) (Q : Grids G) :=
  ∀ {a x} (t : (F.nerve a).obj x), P.has t → Q.has ((m.app a).app t)

variable {F : Family S (n+1)} {G : Family T (n+1)}
    {U : Layer S} {V : Layer T} {P : Grids F} {Q : Grids G}
    (m : Morphism f F G) (M : Mark F U) (N : Mark G V)
    (v : Step f U V) (e : ∀ a t, (m.app a).app (M.val t) = N.val (v.val a t))

theorem selected (h : d < 4) {P : Grids M.inside} {Q : Grids N.inside}
    (w : Carries (m.higher M.embedding N.embedding v e) P Q) :
    m.Carries (M.select P h) (N.select Q h) := by
  rintro a x t ⟨p⟩
  refine ⟨fun i u => v.val a (p.node i u),?_,?_⟩
  · intro i u
    exact ((m.app _).natural _ _).symm.trans
      ((congrArg (m.app _).app (p.vertex _ _)).trans (e _ _))
  intro j
  obtain ⟨z,k,u⟩ := p.slot j
  exact ⟨_,w _ k,(congrArg (m.app a).app u).trans ((m.app a).natural _ _)⟩
end Morphism
end Family
end
end WeakUnits.Cells
