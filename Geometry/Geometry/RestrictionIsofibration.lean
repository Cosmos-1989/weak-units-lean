module
public import Geometry.DiagramEndpoints

@[expose] public section

/-! # Restriction of diagrams along a monomorphism lifts isomorphisms at either endpoint -/

namespace WeakUnits.Geometry.Joyal
open CategoryTheory Opposite SSet Limits
open scoped Simplicial
noncomputable section
universe u
variable {X Y Z W : SSet.{u}} {m n : ℕ} {p : X ⟶ Y} {i : Fin (n + 2)}

open MonoidalCategory MonoidalClosed
variable {P : X _⦋0⦌ → Prop}

open SimplicialHo

open SSet.HomotopyCategory (homMk)
open Joyal.Prism (atPoint endAt Good)

/-- Transport a specified invertible edge with a prescribed lift of either endpoint. -/
def LiftsIsos (p : X ⟶ Y) := ∀ (j : Fin 2) (x : X _⦋0⦌) (e : Y _⦋1⦌),
  IsoEdge (X := Y) e → Y.δ j e = p.app _ x →
    ∃ t : X _⦋1⦌, IsoEdge (X := X) t ∧ X.δ j t = x ∧ p.app _ t = e

theorem lift_at [X.Quasicategory] (i : Y ⟶ Z) [Mono i]
    (f : Δ[1] ⊗ Y ⟶ X) (g : Z ⟶ X) (j : Fin 2)
    (e : endAt _ j ≫ f = i ≫ g) (h : Good f) :
    ∃ F : Δ[1] ⊗ Z ⟶ X, endAt _ j ≫ F = g ∧ Δ[1] ◁ i ≫ F = f ∧ Good F := by
  let _ := Inv.both X j i (show Mono i from inferInstance)
  have s : CommSq (Inv.name f h) i (Inv.atEnd X j) g :=
    ⟨by rw [Inv.atEnd_fac,Inv.path_name,e]⟩
  exact ⟨Inv.path s.lift,(Inv.atEnd_fac _ _).symm.trans s.fac_right,
    by rw [← Inv.path_pre,s.fac_left,Inv.path_name],Inv.good _⟩

theorem pre_lifts_isos (i : Y ⟶ Z) [Mono i] (X : SSet.{u}) [X.Quasicategory] :
    LiftsIsos ((pre i).app X) := by
  intro j x e he hx
  obtain ⟨g,rfl⟩ := (vertices Z X).surjective x
  obtain ⟨f,rfl⟩ := (directedEquiv Y X).surjective e
  let k := j.rev
  have b : k.rev = j := Fin.rev_rev j
  change (diagrams Y X).δ j (directed f) = _ at hx
  rw [← b,directed_end,vertices_pre] at hx
  obtain ⟨F,l,r,h⟩ := lift_at i f g k ((vertices _ _).injective hx) ((good_iff f).mpr he)
  exact ⟨directed F,(good_iff F).mp h,by rw [← b,directed_end,l],
    by rw [directed_restrict,r]; rfl⟩

theorem restriction_isofibration (i : Y ⟶ Z) [Mono i] (X : SSet.{u}) [X.Quasicategory] :
    InnerFibration ((pre i).app X) ∧ LiftsIsos ((pre i).app X) :=
  ⟨restrict_inner i X,pre_lifts_isos i X⟩

theorem LiftsIsos.walk [X.Quasicategory] [Y.Quasicategory] [InnerFibration p]
    (h : LiftsIsos p) (g : interval ⟶ Y) (x : X _⦋0⦌) (e : g.app _ (bit 0) = p.app _ x) :
    ∃ t : interval ⟶ X, t.app _ (bit 0) = x ∧ t ≫ p = g := by
  obtain ⟨a,u,v,w⟩ := h 1 x (g.app _ (arc 0 1).edge) ((iso_arc 0 1).map g)
    (((arc 0 1).map g).src_eq.trans e)
  obtain ⟨t,r,l⟩ := extend_over (p := p) (edgeOf (X := X) a) u g w
  exact ⟨t,((arc 0 1).map t).src_eq.symm.trans ((congrArg (X.δ 1) r).trans v),l⟩

end
end WeakUnits.Geometry.Joyal
