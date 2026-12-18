module
public import WeakUnits.EdgeSieve

@[expose] public section

/-! # Extending a motion on the spine while keeping a second supported part constant -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Boundary
noncomputable section
open Pasting (PartialMap)
open Pasting.Arc (atEnd Still)
variable {Z : Simp}

variable {A : Boundary (restrict W X) Z} {S : Support C} {B D : Part (yo (C := C) x)}

theorem Good.fixed_edge (g : Good A S) (k : S.Supported B) (d : Below (S.core x) B)
    (j : S.Supported D) (e : Fin 2 → (X.obj x).obj 0) (p : Label B (X.level 1))
    (v : ∀ {y} (f : C.hom y x) r i, atEnd (p.val f r) i = (X.act f).app (e i))
    (common : ∀ {y} (f : C.hom y x) r, D.has f →
      p.val f r = (X.obj y).constant ((X.act f).app (e 0)) 1)
    (fixed : ∀ {y} (f : C.hom y x), D.has f → ∀ i, (X.act f).app (e i) = (X.act f).app (e 0))
    (inh : ∀ y, Nonempty (C.hom C.pt y)) (verts : ∀ f : C.hom C.pt x, D.has f) :
    ∃ u : (X.obj x).obj 1, (∀ i, atEnd u i = e i) ∧
      (∀ {y} (f : C.hom y x) r, (X.act f).app u = p.val f r) ∧
      ∀ {y} (f : C.hom y x), D.has f → (X.act f).app u =
        (X.obj y).constant ((X.act f).app (e 0)) 1 := by
  let t := (X.obj x).constant (e 0) 1
  let q := sections (X.level 1) D t
  have qr {y} (f : C.hom y x) r :
      q.val f r = (X.obj y).constant ((X.act f).app (e 0)) 1 := (X.act f).natural _ _
  obtain ⟨w,l,r⟩ := p.glue q fun f k a => (common f k a).trans (qr f a).symm
  have same {y} (f : C.hom y x) (a : D.has f) :
      w.val f (.inr a) = (X.obj y).constant ((X.act f).app (e 0)) 1 :=
    (Label.at_eq r f a).trans (qr f a)
  obtain ⟨a⟩ := inh x
  have h (i) : (A.proj x).app (e i) = atEnd ((A.proj x).app t) i :=
    (g.allMaps a _).symm.trans ((congrArg (A.proj _).app (fixed _ (verts a) i)).trans
      ((g.allMaps _ _).trans ((congrArg (A.proj _).app (Pasting.Arc.constant _ _).symm).trans
        (Pasting.Arc.natural _ t i))))
  have z {y} (f : C.hom y x) (s) : (A.proj y).app (w.val f s) = (A.proj x).app t := by
    obtain ⟨a⟩ := inh y
    exact (g.allMaps a _).symm.trans ((congrArg (A.proj _).app
      ((w.natural _ _ s).symm.trans (Label.at_eq r _ (verts (C.mul a f))))).trans
        (g.allMaps _ _))
  have b {y} (f : C.hom y x) (s) i : atEnd (w.val f s) i = (X.act f).app (e i) := by
    rcases s with s|s
    · exact (congrArg (fun x => atEnd x i) (Label.at_eq l f s)).trans (v _ _ _)
    exact (congrArg (fun x => atEnd x i) (same f s)).trans
      ((Pasting.Arc.constant _ _).trans (fixed f s i).symm)
  obtain ⟨u,y,_,b⟩ := g.edge (k.union j) (d.trans (B.left D)) e w _ h z b
  exact ⟨u,y,fun f a => (b f (.inl a)).trans (Label.at_eq l f a),
    fun f a => (b f (.inr a)).trans (same f a)⟩
end
end Boundary
end Positive
end WeakUnits.Theta
