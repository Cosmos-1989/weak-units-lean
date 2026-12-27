module
public import Geometry.RectangularNerve

@[expose] public section

/-! # The diagonal remembers all vertical edges as marked edges -/

namespace WeakUnits.Geometry.Rectangular
open CategoryTheory Opposite Tamsamani
open scoped Simplicial
noncomputable section
universe u v
open Rezk.Kan hiding cut
open Tamsamani.Transfer (Part)
open Large (simplex delta encode decode)
open Joyal (IsoEdge isoEdge_id)
open Joyal.Alternating (cut cut_id cut_comp cut_map)
open MonoidalCategory MonoidalClosed
variable {m n k l r : ℕ}

variable {A B C : Space.{u} 1} {X Y Z : SSet.{max 1 u}}

abbrev hor (a : Delta k m) : Op (n := 1) (k,()) (m,()) := (a,())

def diag (A : Space.{u} 1) : SSet.{max 1 u} where
  obj t := ULift.{1} (A.pt (t.unop.len,()) t.unop.len)
  map d := ↾fun x => ⟨A.res (hor (delta d.unop)) (delta d.unop) x.down⟩
  map_id _ := by ext x; exact A.ident x.down
  map_comp f g := by
    ext x
    exact (A.comp (hor (delta g.unop)) (hor (delta f.unop)) (delta g.unop) (delta f.unop) x.down).symm

def onDiag (f : Hom A B) : diag A ⟶ diag B where
  app _ := ↾fun x => ⟨f.app x.down⟩
  naturality _ _ d := by
    apply ConcreteCategory.hom_ext
    intro x
    exact ULift.ext (f.nat (hor (delta d.unop)) (delta d.unop) x.down)

instance (U : Part A) : Mono (onDiag (incl U)) := by
  rw [NatTrans.mono_iff_mono_app]
  intro a
  apply (CategoryTheory.mono_iff_injective _).mpr
  intro x y e
  exact ULift.ext (Subtype.ext (congrArg ULift.down e))

def vertical (z : A.pt (0,()) 1) : (diag A) _⦋1⦌ :=
  ⟨A.res (Delta.drop 1,()) (Delta.ident _) z⟩

def Respects (f : diag A ⟶ X) := ∀ z : A.pt (0,()) 1, IsoEdge (X := X) (f.app _ (vertical z))

def read (f : Hom A (nerve X)) : diag A ⟶ X where
  app _ := ↾fun x => (f.app x.down).app (Delta.ident _) (Delta.ident _)
  naturality a b d := by
    apply ConcreteCategory.hom_ext
    intro x
    let r := delta d.unop
    have e := f.nat (hor r) r x.down
    have t := (f.app x.down).nat r (Delta.ident _) (Delta.ident _)
    unfold cut at t
    rw [show simplex r = d.unop from Large.simplex_delta _,Quiver.Hom.op_unop] at t
    exact (congrArg (fun v : Grid X _ _ => v.app (Delta.ident _) (Delta.ident _)) e).trans t.symm

theorem read_respects (f : Hom A (nerve X)) : Respects (read f) := by
  intro z
  have d := f.nat (hor (Delta.drop 1)) (Delta.ident 1) z
  change IsoEdge (X := X) ((f.app (A.res (hor (Delta.drop 1)) (Delta.ident 1) z)).app
    (Delta.ident 1) (Delta.ident 1))
  rw [d]
  exact (f.app z).inv 0 _

theorem read_pre (g : Hom A B) (f : Hom B (nerve X)) :
    read (g.comp f) = onDiag g ≫ read f := rfl

theorem read_post (f : Hom A (nerve X)) (g : X ⟶ Y) :
    read (f.comp (map g)) = read f ≫ g := rfl

end
end WeakUnits.Geometry.Rectangular
