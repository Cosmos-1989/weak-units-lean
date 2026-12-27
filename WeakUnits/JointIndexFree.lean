module
public import WeakUnits.JointIndexMap

@[expose] public section

/-! # Evaluation at any index preserves injective fibrancy -/
namespace WeakUnits.Theta.Indexed
open Site Ordinary Bar
open Pasting (Map Simp Arrow PartialMap Sub KanFibration TrivialFibration KanObject HEquiv)
open Pasting.Arc (atEnd)
noncomputable section
variable {J : Category.{0,0}} {C : Cat} {a b c : J.Obj} {x y z : C.Obj} {m n k : Nat}
variable {L M N : Source J C} {T R S : Target J C} {X : SetPre C} {A : Part X} {Y : Pre C}
open Positive
namespace JointSite
variable {Z W : Pre (site J C)}

namespace Free
open Pasting (discrete)
variable (b : J.Obj) {P Q : Pre C}

def obj (b : J.Obj) (P : Pre C) : Target J C where
  obj a :=
    { obj := fun x => times (discrete (J.Hom a b)) (P.obj x)
      act := fun f => Row.Free.copy (J.Hom a b) (P.act f)
      ident := fun t => Prod.ext rfl (P.ident t.2)
      comp := fun f g t => Prod.ext rfl (P.comp f g t.2) }
  res i := ⟨fun _ => ⟨fun t => (J.mul i t.1,t.2),fun _ _ => rfl⟩,fun _ _ => rfl⟩
  one t := Prod.ext (J.left t.1) rfl
  mul i j t := Prod.ext (J.assoc i j t.1).symm rfl

def map (p : Transform P Q) : Change (obj b P) (obj b Q) where
  val a := ⟨fun x => Row.Free.copy (J.Hom a b) (p.val x),fun f t =>
    Prod.ext rfl (p.natural f t.2)⟩
  natural _ _ := rfl

theorem mono (p : Transform P Q) (h : ∀ x n, Function.Injective (@(p.val x).app n)) :
    ∀ a x n, Function.Injective (@(((map b p).val a).val x).app n) := by
  intro a x n t u e
  have l := congrArg (fun v : (((obj b Q).obj a).obj x).obj n => v.1) e
  have r := congrArg (fun v : (((obj b Q).obj a).obj x).obj n => v.2) e
  exact Prod.ext l (h x n r)

variable {b}

def expand (g : Transform P (T.obj b)) : Change (obj b P) T where
  val _ :=
    { val := fun x => ⟨fun t => ((T.res t.1).val x).app ((g.val x).app t.2),
        fun u t => (congrArg ((T.res t.1).val x).app ((g.val x).natural u t.2)).trans
          (((T.res t.1).val x).natural u _)⟩
      natural := fun f t => (congrArg ((T.res t.1).val _).app (g.natural f t.2)).trans
        ((T.res t.1).natural f _) }
  natural i t := (T.mul i t.1 _).symm

def reduce (g : Change (obj b P) T) : Transform P (T.obj b) where
  val x := ⟨fun t => ((g.val b).val x).app (J.one b,t),
    fun u t => ((g.val b).val x).natural u (J.one b,t)⟩
  natural f t := (g.val b).natural f (J.one b,t)

theorem at_index (k : Injective T) (b) : InjectiveFibrant (T.obj b) := by
  intro P Q i m w p
  obtain ⟨g,l⟩ := k (map b i) (mono b i m) (fun a x => Row.Free.vertical _ (w x))
    (expand (T := T) p)
  refine ⟨reduce g,Transform.ext fun x n t => ?_⟩
  exact (l b x n (J.one b,t)).trans (T.one ((p.val x).app t))

end Free

theorem row_injective (k : InjectiveFibrant Z) (b) : InjectiveFibrant (row Z b) :=
  Free.at_index (injective k) b

end JointSite

end
end WeakUnits.Theta.Indexed
