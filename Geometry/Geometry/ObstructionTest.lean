module
public import Geometry.ExtensionSpaces

@[expose] public section

/-! # The obstruction over any old subpresheaf in Lemma 9.2 -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Pasting (Contraction KanObject HEquiv)
open Pasting.Fillers (Acyclic finish terminate basepoint)
open Pasting.Arc (atEnd)

namespace Extension
open Theta.Positive.PureSite.Term
open Theta.Positive.PureSite.Term.Step
variable {n r : ℕ} {P : SetPre (siteCat n)}
    {p : Cell P} {A : Step p} {Y : Pre (siteCat n)}
    {e : Fin 2 → (Theta.Site.space (full A.larger) Y).obj 0}
    {g : (Theta.Site.space A.smaller Y).obj 1}
    {h : ∀ j, (select Y (top A.smaller)).app (e j) = atEnd g j}

/-- The loop condition refers to the actual homomorphism of fundamental
groups. The lifting and attaching data are retained in the simplicial test. -/
structure Test (A : Step p) {Y : Pre (siteCat n)}
    (e : Fin 2 → (Theta.Site.space (full A.larger) Y).obj 0)
    (g : (Theta.Site.space A.smaller Y).obj 1)
    (h : ∀ j, (select Y (top A.smaller)).app (e j) = atEnd g j) (r : ℕ) : Prop where
  criterion : A.Criterion e g h r
  transports : ContractibleSpace (space (A.transports e g h))
  choices : ContractibleSpace (space (A.choicesSpace e g h))
  independent : ∀ {s t : (A.transports e g h).obj 0}
    (c : Contraction (finish s)) (d : Contraction (finish t)),
    ∃ H : ContinuousMap.HomotopyEquiv (space (pathSpace s)) (space (pathSpace t)),
      ∀ b b', ContinuousMap.Homotopic
        (H.toFun.comp (realize (obstructionMap c b)).hom) (realize (obstructionMap d b')).hom
  null_iff : ∀ {s : (A.transports e g h).obj 0} (c : Contraction (finish s)) b,
    A.CanExtend e g ↔ (realize (obstructionMap c b)).hom.Nullhomotopic
  loops : r = 1 → ∀ {s : (A.transports e g h).obj 0} (c : Contraction (finish s)) b v,
    A.CanExtend e g ↔ Holonomy.ZeroAt (obstructionMap c b) v
  automatic : r ≠ 1 → A.CanExtend e g
  extensions : A.CanExtend e g ↔ ContractibleSpace (space (A.paths e g))

theorem test_of (w : A.Criterion e g h r) (k : SegalFibrant (system n) Y)
    (u : ∃ i, Obstruction.Connected (Term.presentations p).Hom i)
    (a : 1 < r → Nonempty (Bar.Contracts (Term.presentations p))) : Test A e g h r := by
  have automatic (ne : r ≠ 1) : A.CanExtend e g := by
    by_cases z : r = 0
    · exact w.automatic z
    obtain ⟨s⟩ := Acyclic.point w.choices.1
    obtain ⟨b⟩ := Acyclic.point w.choices.2.1
    obtain ⟨c⟩ := w.choices.2.2 s
    exact (w.test c b).mpr (null_of_contraction _ (a (by omega)).some)
  refine ⟨w,acyclic_space w.choices.1,acyclic_space w.choices.2.1,
    fun c d => independence k c d,?_,?_,automatic,contracts_iff w⟩
  · intro s c b
    refine ⟨fun v => Holonomy.realize_null ((w.test c b).mp v),fun m => ?_⟩
    by_cases l : r = 1
    · subst r
      obtain ⟨i,_⟩ := u
      exact (loop_criterion w c b (Bar.String.const i 0)).mpr (fun l => Loops.null m l)
    exact automatic l
  rintro rfl _ c b v
  exact loop_criterion w c b v

open Cells.Native.FreeSource

def Obstruction (p : Cell P) (Y : Pre (siteCat n)) (r : ℕ) : Prop :=
  (∃ A : Step p, ∀ q, A.old q ↔ Factor P q p) ∧
  ∀ (A : Step p) (e : Fin 2 → (Theta.Site.space (full A.larger) Y).obj 0)
    (g : (Theta.Site.space A.smaller Y).obj 1)
    (h : ∀ j, (select Y (top A.smaller)).app (e j) = atEnd g j), Test A e g h r

theorem upgrade (t : ObstructionAt p Y r) (k : SegalFibrant (system n) Y)
    (u : ∃ i, WeakUnits.Obstruction.Connected (Term.presentations p).Hom i)
    (a : 1 < r → Nonempty (Bar.Contracts (Term.presentations p))) : Obstruction p Y r :=
  ⟨t.1,fun _ e g h => test_of (t.2 _ e g h) k u a⟩

end Extension

end
end WeakUnits.Geometry
