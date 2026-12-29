module
public import WeakUnits.AssembleLocalSystem

@[expose] public section

/-! # The fibres of a disjoint union recover the original diagram naturally -/
namespace WeakUnits.Theta.Bisimplex
open Site Pasting
noncomputable section
namespace Total
variable {a b c k l m n : Nat} {X Y Z : Pre delta} {A B E K L S : Simp}
namespace SimplexIndex

def insert (D : Values S) : Change D (fibres (index D)) where
  val x := ⟨fun t => ⟨⟨x.2,t⟩,rfl⟩,fun _ _ => rfl⟩
  natural f t := Subtype.ext (move_to D _ f.property t).symm

theorem insert_one (D : Values S) (x : Cell S) (n : Nat) :
    Function.Injective (@((insert D).val x).app n) := by
  intro u v h
  exact eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2

theorem insert_trivial (D : Values S) (x : Cell S) : TrivialFibration ((insert D).val x) := by
  apply TrivialFibration.of_bijective (insert_one D x)
  rcases x with ⟨m,x⟩
  rintro n ⟨⟨y,t⟩,e⟩
  change S.obj m at y
  change (D.obj ⟨m,y⟩).obj n at t
  change y = x at e
  subst x
  exact ⟨t,rfl⟩

def recover (D : Values S) (x : Cell S) : SimpIso (D.obj x) ((fibres (index D)).obj x) :=
  let h := Classical.choice (TrivialFibration.contracts (insert_trivial D x))
  ⟨(insert D).val x,h.sectionMap,fun t => insert_one D x _ (h.right (((insert D).val x).app t)),h.right⟩

theorem gathered_good {D : Values S} (h : Good D) : Good (fibres (index D)) := by
  constructor
  · intro x
    exact KanFibration.domain (TrivialFibration.kan (recover D x).symm.trivial) (h.kan x)
  intro x y f
  have w : ((insert D).val y).thenMap ((fibres (index D)).res f) =
      (D.res f).thenMap ((insert D).val x) :=
    Map.ext fun t => ((insert D).natural f t).symm
  apply HEquiv.cancel_left (HEquiv.of_iso (recover D y))
  change HEquiv (((insert D).val y).thenMap _)
  rw [w]
  exact (h.localize f).comp (.of_iso (recover D x))

theorem columns {D : Values S} (h : Good D) : Columns (gather D) :=
  ((fibre_system _).mp (gathered_good h)).1

theorem locally_constant {D : Values S} (h : Good D) : Local (index D) :=
  ((fibre_system _).mp (gathered_good h)).2

end SimplexIndex
end Total
end
end WeakUnits.Theta.Bisimplex
