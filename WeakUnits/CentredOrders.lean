module
public import WeakUnits.TableOrder

@[expose] public section

/-! # A single subdivision admitting a least common refinement with each object -/
namespace WeakUnits.Cells.Plane.Tiling
open Native
open Theta Theta.Site Theta.Strings Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Band Panel
variable {O : Type} {U : Layer (objects O).next} {G : U.Ends → Type}
    {x y z : Tile G} {l m n k : Nat} {X Y : Profile 2} {P Q : Profile 1}
noncomputable section

def Centred {A : Type} (R : A → A → Prop) :=
  ∃ b, ∀ a, ∃ u, R a u ∧ R b u ∧ ∀ z, R a z → R b z → R u z

theorem Centred.along {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
    (h : Centred R) (f : A → B) (o : ∀ y, ∃ x, f x = y)
    (v : ∀ x y, S (f x) (f y) ↔ R x y) : Centred S := by
  obtain ⟨b,h⟩ := h
  refine ⟨f b,fun y => ?_⟩
  obtain ⟨a,rfl⟩ := o y
  obtain ⟨u,i,j,k⟩ := h a
  refine ⟨f u,(v _ _).mpr i,(v _ _).mpr j,fun z => ?_⟩
  obtain ⟨w,rfl⟩ := o z
  exact fun p q => (v _ _).mpr (k w ((v _ _).mp p) ((v _ _).mp q))

theorem Centred.operator {A : Type} {R : A → A → Prop} (h : Centred R)
    (r : ∀ a, R a a) (t : ∀ {a b c}, R a b → R b c → R a c)
    (p : ∀ {a b}, R a b → R b a → a = b) :
    ∃ (b : A) (F : A → A), (∀ a, R a (F a) ∧ R b (F a)) ∧
      (∀ a c, R a c → R (F a) (F c)) ∧
      (∀ a, F a = a ↔ R b a) ∧ ∀ a, F (F a) = F a := by
  obtain ⟨b,h⟩ := h
  let f (a) := (h a).choose
  have s (a) := (h a).choose_spec
  have k (a) : f a = a ↔ R b a :=
    ⟨fun e => e ▸ (show R b (f a) from (s a).2.1),fun m => p ((s a).2.2 a (r _) m) (s a).1⟩
  exact ⟨b,f,fun a => ⟨(s a).1,(s a).2.1⟩,
    fun a c v => (s a).2.2 _ (t v (s c).1) (s c).2.1,k,fun a => (k _).mpr (s a).2.1⟩

theorem of_reflection {J : Ordinary.Category.{0,0}} {P : J.Obj → Prop}
    (F : ∀ x, Bar.Reflection (J := J) P x) (b : J.Obj) (e : P b)
    (up : ∀ {x y}, P x → J.Hom x y → P y) (first : ∀ y, P y → Nonempty (J.Hom b y)) :
    Centred (fun x y => Nonempty (J.Hom x y)) := by
  refine ⟨b,fun a => ⟨(F a).obj,⟨(F a).enter⟩,first _ (F a).visible,?_⟩⟩
  rintro z ⟨f⟩ ⟨g⟩
  exact ⟨((F a).extend (up e g) f).choose⟩

end
end WeakUnits.Cells.Plane.Tiling
