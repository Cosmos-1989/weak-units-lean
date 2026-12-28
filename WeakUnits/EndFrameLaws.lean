module
public import WeakUnits.EndFrameProducts

@[expose] public section

variable {width : Nat}

/-! # Realization of the strict laws on the frame of invertible cells -/
namespace WeakUnits.Cells.Native.Labels.Arrays.PointModel
open WeakUnits.Ordinary
open WeakUnits.Theta WeakUnits.Theta.Site WeakUnits.Theta.Positive
open Realization (send realize Pointwise)
open Rect.Prolong.Tables (ProductCompatible)
variable {B : Type} {d : Nat} {S : Signature B d width} {A : Layer S}
    {a : B} {x : A.X a} {L : Layer A.next} {K : Layer L.next}
    {h : d < width} {j : d+1 < width}
noncomputable section

variable {Y : Layer K.next} {l : d+2 < width}

variable {F : FamilyOf (n := 3) (extend h (extend j (extend l (Native.constant Y (site 0)))))}
  {k : ProductCompatible (down (down (down F)))}
  (u : LayerTest (n := 0) (down (down F)) k)
  (v : LayerTest (n := 1) (down F) u.products)
  (w : LayerTest (n := 2) F v.products)

open WeakUnits.Tiles (Frame Bifunctor FullOn)
namespace EndFrame
variable {p q r s t z : Cells.Hom L x x}


theorem node_eq {T : Frame} {p q r s : T.Obj} {b c : (T.hom p q).Obj} {b' c' : (T.hom r s).Obj}
    {f : Iso (T.hom p q) b c} {g : Iso (T.hom r s) b' c'}
    (i : p = r) (j : q = s) (k : HEq b b') (l : HEq c c') (m : HEq f.to g.to) :
    Frame.Box.node f = Frame.Box.node g := by
  cases i
  cases j
  cases k
  cases l
  exact congrArg Frame.Box.node (Frame.iso_ext (eq_of_heq m))

theorem laws (x : A.X a) : (frame u v w x).Laws := by
  let y := high h x x x
  constructor
  · intro p q r s t z a b c d e f u v w
    let l := low y p q r s
    let m := low y (L.op y p r) (L.op y q s) t z
    let n := low y r s t z
    let o := low y p q (L.op y r t) (L.op y s z)
    refine node_eq (L.laws.1 y y y y _ _ _) (L.laws.1 y y y y _ _ _)
      (assoc_heq K l m n o a c e) (assoc_heq K l m n o b d f) ?_
    exact assoc_heq Y (low l a b c d) (low m _ _ e f) (low n c d e f) (low o a b _ _)
      u.to v.to w.to
  · intro p q r s a b c d e f u v w
    let l := high j p q r
    let m := high j p r s
    let n := high j q r s
    let o := high j p q s
    refine node_eq rfl rfl (assoc_heq K l m n o a c e) (assoc_heq K l m n o b d f) ?_
    exact assoc_heq Y (low l a b c d) (low m _ _ e f) (low n c d e f) (low o a b _ _)
      u.to v.to w.to
  intro p q r s t z a b c d₀ e f g k u v w i
  let ab := high j p q r
  let cd := high j s t z
  let ef := low y p r s z
  let ac := low y p q s t
  let bd := low y q r t z
  let gh := high j (L.op y p s) (L.op y q t) (L.op y r z)
  have ij : (⟨d,h⟩ : Fin width) < ⟨d+1,j⟩ := Nat.lt_succ_self _
  refine node_eq rfl rfl (rect_heq K ij ab cd ef ac bd gh a c e g)
    (rect_heq K ij ab cd ef ac bd gh b d₀ f k) ?_
  exact rect_heq Y ij (low ab a b c d₀) (low cd e f g k) (low ef _ _ _ _)
    (low ac a b e f) (low bd c d₀ g k) (low gh _ _ _ _) u.to v.to w.to i.to

end EndFrame

end
end WeakUnits.Cells.Native.Labels.Arrays.PointModel
