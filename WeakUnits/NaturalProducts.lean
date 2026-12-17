module
public import WeakUnits.StrictHom

@[expose] public section

/-! # Every natural binary operation on strict nerves preserves inner composition -/
namespace WeakUnits.Theta.Strings
open Site Collapse.Wreath
open Pasting (Arrow)
variable {C : Cat} {S : Support C} {x y z : C.Obj} {X Y Z : Shape C}
    {m n : Nat} {K L : SetPre (wreath C)}

structure Binary (K L M : SetPre (wreath C)) where
  val : ∀ {X}, K.obj X → L.obj X → M.obj X
  natural : ∀ {X Y} (f : Hom X Y) p q,
    M.res f (val p q) = val (K.res f p) (L.res f q)

namespace Binary
variable {M : SetPre (wreath C)} (F : Binary K L M)
    {a b d : (homs K).obj x} {r t u : (homs L).obj x}

theorem preserves (s : Spine K) (v : Spine L) (w : Spine M)
    (ab : dst K a = src K b) (rt : dst L r = src L t) :
    F.val (product s a b) (product v r t) = product w (x := x) (F.val a r) (F.val b t) := by
  let p := s.build (double ab)
  let q := v.build (double rt)
  let z := F.val p q
  have g (i : Fin 2) : (Strip.read M z).col i =
      F.val ((double ab).col i) ((double rt).col i) :=
    (F.natural (column (rep x 2) i) p q).trans (both F.val (s.col (double ab) i) (v.col (double rt) i))
  have first : part M x 2 z 0 1 (by decide) (by decide) = F.val a r :=
    (part_adj z (0 : Fin 2)).trans (g _)
  have last : part M x 2 z 1 2 (by decide) (by decide) = F.val b t :=
    (part_adj z (1 : Fin 2)).trans (g _)
  rw [product_span s ab,product_span v rt,← first,← last,product_eq w z]
  exact (F.natural (ray (allId x 2) 0 2 (by decide) (Nat.le_refl _)) p q).symm

variable {a₀ a₁ a₂ : K.obj (pt C)} {b₀ b₁ b₂ : L.obj (pt C)}

noncomputable def onArrows (p : (between K a₀ a₁).obj x) (q : (between L b₀ b₁).obj x) :
    (between M (F.val a₀ b₀) (F.val a₁ b₁)).obj x :=
  ⟨F.val p.val q.val,
    (F.natural (source x) p.val q.val).trans (both F.val p.property.1 q.property.1),
    (F.natural (target x) p.val q.val).trans (both F.val p.property.2 q.property.2)⟩

theorem interchange (s : Spine K) (v : Spine L) (w : Spine M)
    (p : (between K a₀ a₁).obj x) (q : (between K a₁ a₂).obj x)
    (r : (between L b₀ b₁).obj x) (t : (between L b₁ b₂).obj x) :
    F.onArrows (compose s p q) (compose v r t) =
      compose w (F.onArrows p r) (F.onArrows q t) :=
  Subtype.ext (F.preserves s v w (p.property.2.trans q.property.1.symm)
    (r.property.2.trans t.property.1.symm))

end Binary
end WeakUnits.Theta.Strings
