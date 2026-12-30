module
public import Geometry.PureRelativeTheorem
public import WeakUnits.UniversalSourceComparison

@[expose] public section

/-! # Realizing the relative lifting property on the intrinsic families -/
namespace WeakUnits.Geometry.Sites.Prescribed.Universal
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Diagrams (Pure)
noncomputable section
open Theta.Indexed Theta.Indexed.Computads
open Cells Cells.Native Cells.Native.Levels Cells.Native.Diagram
open Cells.Plane Cells.Plane.Comparison
open Theta.Positive.PureSite.Term (Cell Closed sections)
open Theta.Positive.PureSite.Extension
open Inert (domain includePart)
variable {n : ℕ} {U : SetPre (siteCat n)} {V : Pre (siteCat n)}
    {Y : SetPre (siteCat 4)} {R : Pre (siteCat 4)}
    {P : Four.{0}} {A : Fin 2 → Four.{0}} {Z : Pure} {X : Full (theta 4)}

variable (T : Part U) (F : Domains U V Y R)

structure Extensions (q : Fin 2 → (nerve Y ⟶ Z)) : Prop where
  whole : Prescribed.Comparison (embedding (F.part T)) q
  family : ∀ {D : Cell U → Prop} (d : Closed D),
    Prescribed.Comparison (includePart ((F.part T).left (F.part (sections d))))
      (fun j => embedding (region T F d) ≫ q j)
  between : ∀ {D G : Cell U → Prop} (d : Closed D) (g : Closed G)
    (i : Below (region T F d) (region T F g)),
    Prescribed.Comparison (includePart i) (fun j => embedding (region T F g) ≫ q j)
  finish : ∀ {D : Cell U → Prop} (d : Closed D),
    Prescribed.Comparison (embedding (region T F d)) q

theorem of_labels (r : Y.obj none → False) (q : Fin 2 → NatMap Y (R.level 0))
    (h : Computads.Families T F (fun j => (q j).label)) :
    Extensions T F (fun j => Prescribed.labels r R (q j)) := by
  let m := emptyPart r
  exact ⟨full_to_nerve _ (realize (m _) (m _) _ _ h.whole),
    fun d => realize (m _) (m _) _ _ (h.family d),
    fun d g i => realize (m _) (m _) i _ (h.between d g i),
    fun d => full_to_nerve _ (realize (m _) (m _) _ _ (h.finish d))⟩

theorem recover_target (q : Fin 2 → (nerve Y ⟶ Z)) (e : target R = Z)
    (h : Extensions T F (fun j => q j ≫ eqToHom e.symm)) : Extensions T F q := by
  subst Z
  simpa only [eqToHom_refl,Category.comp_id] using h

end
end WeakUnits.Geometry.Sites.Prescribed.Universal
