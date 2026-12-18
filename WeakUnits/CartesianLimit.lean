module
public import WeakUnits.LimitPullback

@[expose] public section

/-! # Cartesian squares of fibrations pass to coherent limits -/
namespace WeakUnits.Bar
open Ordinary Pasting
variable {J K L : Category.{0,0}} {m n k : Nat}

open Theta.Site (simplexMap)
variable {X Y Z : Simp} {P Q R : Diagram J}

namespace Diagram

variable {S : Diagram J}
open Pasting.Fork (Pair)

namespace NatMap
variable (a : NatMap P R) (b : NatMap Q R) (f : NatMap S P) (g : NatMap S Q)
    (w : ∀ j, ∀ {m} (t : (S.obj j).obj m), (a.val j).app ((f.val j).app t) =
      (b.val j).app ((g.val j).app t))

theorem cartesian (l : ∀ j, KanFibration (g.val j)) (k : ∀ j, KanFibration (a.val j))
    (u : ∀ j, KanObject (Q.obj j))
    (e : ∀ j, Pasting.Over.Cartesian (g.val j) (a.val j) (w j)) :
    Pasting.Over.Cartesian g.onLimit a.onLimit (meet a b f g w) := by
  apply (Pasting.Over.cartesian_iff _ _ _ (g.kan l) (a.kan k) (limit_kan u)).mpr
  have t : ∀ j, KanObject ((pullback a b).obj j) :=
    fun j => KanFibration.domain (MappingPath.right_kan (k j)) (u j)
  have r := (pair a b f g w).equiv (fun j => KanFibration.domain (l j) (u j)) t
    (fun j => (Pasting.Over.cartesian_iff _ _ _ (l j) (k j) (u j)).mp (e j))
  exact r.comp (HEquiv.of_iso (cut a b))

def reindex (f : NatMap S P) (F : Fun K J) : NatMap (S.reindex F) (P.reindex F) :=
  ⟨fun x => f.val (F.obj x),fun u t => f.natural (F.map u) t⟩

theorem restrict_square (f : NatMap S P) (F : Fun K J) (t : S.limit.obj n) :
    (f.reindex F).onLimit.app ((S.restrict F).app t) =
      (P.restrict F).app (f.onLimit.app t) := rfl

end NatMap

end Diagram
end WeakUnits.Bar
