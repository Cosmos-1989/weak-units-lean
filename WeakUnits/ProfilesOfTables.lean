module
public import WeakUnits.LabelledIntervals

@[expose] public section

/-! # Recovering a pure theta shape from a finite layout -/
namespace WeakUnits.Cells.Plane.Tiling
open Native
open Theta Theta.Site Theta.Strings Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Band Panel
variable {O : Type} {U : Layer (objects O).next} {G : U.Ends → Type}
    {x y z : Tile G} {l m n k : Nat} {X Y : Profile 2} {P Q : Profile 1}
noncomputable section

def shape (s : Layout) : Profile 2 where
  shape := (⟨s.width,fun i => ((Profile.disk 0).copies (s.height i) (s.tall i)).shape⟩ :
    Shape (theta 1))
  pure := by
    refine ⟨2,?_⟩
    rintro e (⟨h,_⟩|⟨i,d,t,rfl⟩)
    · exact (Nat.ne_of_gt s.positive h).elim
    let A := (Profile.disk 0).copies (s.height i) (s.tall i)
    obtain ⟨w,g⟩ := A.pure
    have q := g _ ((PureSite.Binary.tall 1 _).mp A.tall)
    exact congrArg Nat.succ ((g _ t).trans q.symm)
  tall := ⟨⟨0,s.positive⟩,((Profile.disk 0).copies _ (s.tall ⟨0,s.positive⟩)).tall⟩

def sizeOfShape (X : Profile 2) : Layout where
  width := X.outer.len
  positive := X.positive
  height i := (X.slot i).outer.len
  tall i := (X.slot i).positive

theorem record_shape (s : Layout) : sizeOfShape (shape s) = s := rfl

theorem shape_record (X : Profile 2) : shape (sizeOfShape X) = X := by
  have e : (shape (sizeOfShape X)).outer = X.outer := by
    let y : Shape (theta 1) := X.shape
    have k : (shape (sizeOfShape X)).outer.slot = y.slot := by
      funext i
      exact congrArg Profile.shape
        (Division.same_shape (P := (shape (sizeOfShape X)).slot i) (Q := X.slot i) rfl)
    change (⟨y.len,_⟩ : Shape (theta 1)) = ⟨y.len,y.slot⟩
    exact congrArg (Shape.mk y.len) k
  cases X
  unfold Profile.outer at e
  have f {p q : Profile 2} : p.shape = q.shape → p = q := by
    cases p; cases q; intro t; cases t; rfl
  exact f e

theorem proper_iff (X : Profile 2) : (sizeOfShape X).proper ↔ X.large := by
  constructor
  · rintro (h|⟨i,h⟩) g
    · exact Nat.not_le_of_gt h g.1
    exact Nat.not_le_of_gt h (g.2 i).1
  intro k
  by_cases h : 1 < X.outer.len
  · exact .inl h
  right
  apply Classical.byContradiction
  intro q
  apply k
  exact ⟨Nat.le_of_not_gt h,fun i => ⟨Nat.le_of_not_gt (fun w => q ⟨i,w⟩),fun _ => trivial⟩⟩

end
end WeakUnits.Cells.Plane.Tiling
