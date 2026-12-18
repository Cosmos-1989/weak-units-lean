module
public import WeakUnits.ConeRetraction

@[expose] public section

/-! # A cofinality criterion with two compatible natural transformations -/
namespace WeakUnits.Bar
open Ordinary Pasting
variable {J K L : Category.{0,0}} {m n k : Nat}

open Theta.Site (simplexMap)
variable {X Y Z : Simp} {P Q R : Diagram J}

namespace Diagram

theorem deformation (F : Fun K J) (G : Fun J K) (a : Change (ident J) (seq G F))
    (b : Change (ident K) (seq F G)) (e : ∀ x, a.val (F.obj x) = F.map (b.val x)) (P : Diagram J) :
    HEquiv (P.restrict F) := by
  let r := ((P.reindex F).restrict G).thenMap (Deform.along a P).onLimit
  have u : r.thenMap (P.restrict F) = b.endMap (P.reindex F) :=
    Map.ext fun t => Cone.ext fun p v => congrArg
      (fun w => (P.res w).app (t.val (p.post (seq F G)) v)) (e p.first)
  exact ⟨r,.symm (.step (a.homotopy P)),
    .trans (.of_eq u) (.symm (.step (b.homotopy (P.reindex F))))⟩

end Diagram
end WeakUnits.Bar
