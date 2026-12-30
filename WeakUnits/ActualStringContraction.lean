module
public import WeakUnits.ErasureOnNerves

@[expose] public section

/-! # Transferring interval contractions to the original functor on pure presentations -/
namespace WeakUnits.Cells.Plane.Tiling
open Native Band Panel
variable {O : Type} {U : Layer (objects O).next} {G K : U.Ends → Type}
    {x y z : Tile G} {r : Tile K} {n : Nat} {f : Subst G K}
noncomputable section
open Native.Diagram Native.FreeSource Theta.Positive.PureSite
open Theta.Positive.PureSite.Term (Presentation presentations)
open Picture
variable {p : Alphabet.Word (two G)}
theorem on_nerves (h : Seamless (readDisk p)) (k : Seamless (readDisk (f.word p))) :
    (Bar.induced (Term.change f.nerve p)).thenMap (presentationIso k).to =
      (presentationIso h).to.thenMap (Bar.induced (substitute f (readDisk p))) :=
  congrArg Bar.induced (natural_strings h k)

theorem conjugate (h : Seamless (readDisk p)) (k : Seamless (readDisk (f.word p))) :
    Bar.induced (Term.change f.nerve p) =
      ((presentationIso (p := p) h).to.thenMap (Bar.induced (substitute f (readDisk p)))).thenMap
        (presentationIso (p := f.word p) k).inv := by
  rw [← on_nerves h k]
  exact Pasting.Map.ext fun _ => ((presentationIso k).left _).symm

theorem actual_contract (h : Seamless (readDisk p)) (k : Seamless (readDisk (f.word p)))
    {c : StringOf (f.act (readDisk p))}
    (s : Steps (readDisk p) (f.act (readDisk p)) n (replace f) (fun _ => c)) :
    ∃ a, Pasting.Homotopic (Bar.induced (Term.change f.nerve p))
      (Bar.induced (Bar.fix (K := presentations (f.word p)) (presentations p) a)) := by
  let F := onPresentations (f.word p)
  refine ⟨F.obj c,?_⟩
  rw [conjugate h k]
  refine ((s.contract.pre (presentationIso (p := p) h).to).post (Bar.induced F)).trans ?_
  exact .of_eq (Pasting.Map.ext fun _ =>
    Bar.String.ext (fun _ _ => rfl) (fun _ _ _ _ => heq_of_eq (F.one c)))

end
end WeakUnits.Cells.Plane.Tiling
