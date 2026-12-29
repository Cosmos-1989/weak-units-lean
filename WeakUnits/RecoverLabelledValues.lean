module
public import WeakUnits.RowsOfLabelledValues

@[expose] public section

/-! # The fibre over each simplex of a presheaf recovers the assigned value by an isomorphism -/
namespace WeakUnits.Theta.Bisimplex.Total.Families
open Pasting
open Ordinary (Relative RelFun Zigzag DiagramInverses LocalizedInverses)
noncomputable section
variable {C : Cat} {J : Relative.{1,0}} {S T U : Simp} {i j k : C.Obj} {m n : Nat}
variable {B : Bases J C}
namespace Labels
variable {X Y Z : Pre C}
variable {P : Condition} {M N R : IndexedFamily B P}
variable {p : J.Obj} (D : Values (B.obj p))

theorem run_raw {l} (a : C.hom i j) (u : Arrow m n) (t : (sum D j n).obj l) :
    (run (raw p D) a u).app t = (move D a u).app t :=
  move_comp_right D a (Arrow.ident m) u t

def insert : Natural (Transform.id (B.obj p)) D (unpack (raw p D)) where
  val x := ⟨fun t => ⟨⟨x.val,t⟩,rfl⟩,fun _ _ => rfl⟩
  natural f t := Subtype.ext ((move_to D _ _ f.over t).symm.trans (run_raw D _ _ _).symm)

theorem insert_one (x : Cell (B.obj p)) (l : Nat) :
    Function.Injective (@((insert D).val x).app l) := by
  intro u v h
  exact eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2

theorem insert_trivial (x : Cell (B.obj p)) : TrivialFibration ((insert D).val x) := by
  apply TrivialFibration.of_bijective (insert_one D x)
  rcases x with ⟨i,m,x⟩
  rintro n ⟨⟨y,t⟩,e⟩
  change ((B.obj p).obj i).obj m at y
  change (D.obj ⟨i,m,y⟩).obj n at t
  change y = x at e
  subst x
  exact ⟨t,rfl⟩

def recover (x : Cell (B.obj p)) : SimpIso (D.obj x) ((unpack (raw p D)).obj x) :=
  let r := Classical.choice (TrivialFibration.contracts (insert_trivial D x))
  ⟨(insert D).val x,r.sectionMap,fun t => insert_one D x _
    (r.right (((insert D).val x).app t)),r.right⟩

theorem recover_natural {x y : Cell (B.obj p)} (f : Edge x y) :
    (D.res f).thenMap (recover D x).to =
      (recover D y).to.thenMap ((unpack (raw p D)).res f) :=
  Map.ext fun t => (insert D).natural f t

end Labels
end
end WeakUnits.Theta.Bisimplex.Total.Families
