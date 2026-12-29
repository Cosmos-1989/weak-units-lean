module
public import Geometry.ModelPresentations
public import Geometry.PushoutPresheaves
public import Geometry.PresheafFamilies
public import WeakUnits.FrameLifting

@[expose] public section

/-! # The union of the two faces of a simplicial pushout product -/
namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
open HomotopicalAlgebra
noncomputable section
open Theta Theta.Site Theta.Positive
namespace PushoutProduct
open Entire
variable {I : Theta.Cat} {A B X Y : Full I} {K L : SSet.{0}}
  (u : A ⟶ B) (i : K ⟶ L)

theorem mono_parameter (h : Mono i) : ∀ n, Function.Injective (@(extract i).app n) :=
  fun n => (mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app _).mp h (op ⦋n⦌))

abbrev domain := simplicial (Frame.object (readMap u) (extract i))

def edge : tensor B K ⟶ domain u i := maps _ _ (Frame.edge (readMap u) (extract i))
def side : tensor A L ⟶ domain u i := maps _ _ (Frame.side (readMap u) (extract i))
def corner : domain u i ⟶ tensor B L := maps _ _ (Frame.incl (readMap u) (extract i))

theorem edge_eq : edge u i ≫ corner u i = tensorMap (𝟙 B) i := rfl
theorem side_eq : side u i ≫ corner u i = tensorMap u (𝟙 L) := rfl

theorem push (h : Mono u) (k : Mono i) :
    IsPushout (tensorMap u (𝟙 K)) (tensorMap (𝟙 A) i) (edge u i) (side u i) :=
  pushout_of_read (Frame.pushout (readMap u) (extract i) ((mono_iff u).mp h)
    (mono_parameter i k))

theorem monic : Mono (corner u i) :=
  (mono_iff _).mpr (Frame.mono (readMap u) (extract i))

end PushoutProduct
end
end WeakUnits.Geometry.Sites
