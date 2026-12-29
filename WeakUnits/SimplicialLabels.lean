module
public import WeakUnits.FamilyExtensionTest

@[expose] public section

/-! # Embedding a map into a product by recording the labels of every restriction -/
namespace WeakUnits.Pasting.Horn.Classifier
open Theta (times)
open Cylinder (const)
noncomputable section
variable {V W : Type} {X Y Z B C T : Simp} {n m k : Nat}

def labels (V : Type) : Simp where
  obj n := ∀ m, Arrow m n → V
  act u s := fun m f => s m (f.comp u)
  ident _ := rfl
  comp _ _ _ := rfl

abbrev Tags (X : Simp) (V : Type) := ∀ {n}, X.obj n → V

def label (t : Tags X V) : Map X (labels V) where
  app x := fun _ f => t (X.act f x)
  natural u x := by
    funext k f
    exact congrArg t (X.comp f u x)

def value (s : (labels V).obj n) : V := s n (Arrow.ident n)

theorem read_label (t : Tags X V) (x : X.obj n) :
    value ((label t).app x) = t x := congrArg t (X.ident _)

def Separates (p : Map X Y) (t : Tags X V) : Prop :=
  ∀ {n} (x y : X.obj n), p.app x = p.app y → t x = t y → x = y

variable (p : Map X Y) (t : Tags X V)

def image (p : Map X Y) (t : Tags X V) : Family Y (labels V) where
  has {n} a := ∃ x : X.obj n, p.app x = a.1 ∧ @Eq ((labels V).obj n) ((label (X := X) t).app x) a.2
  stable u a h := by
    obtain ⟨x,e,r⟩ := h
    exact ⟨X.act u x,(p.natural u x).trans (congrArg (Y.act u) e),
      ((label t).natural u x).trans (congrArg ((labels V).act u) r)⟩

def embed : Map X (image p t).toSimp :=
  ⟨fun x => ⟨(p.app x,(label t).app x),x,rfl,rfl⟩,
    fun u x => Subtype.ext (Prod.ext (p.natural u x) ((label t).natural u x))⟩

theorem one (s : Separates p t) : ∀ n, Function.Injective (@(embed p t).app n) := by
  intro n x y e
  exact s _ _ (congrArg (fst (image p t)).app e) ((read_label t x).symm.trans
    ((congrArg (fun a => value ((snd (image p t)).app a)) e).trans (read_label t y)))

theorem onto (z : (image p t).toSimp.obj n) : ∃ x, (embed p t).app x = z := by
  obtain ⟨x,a,b⟩ := z.property
  exact ⟨x,Subtype.ext (Prod.ext a b)⟩

end
end WeakUnits.Pasting.Horn.Classifier
