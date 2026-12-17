module
public import WeakUnits.VariableLifting

@[expose] public section

/-! # Descent from injective fibrancy

After fixing a horizontal section, the second external parameter pairs
with the first. The new fixed part is the union of both old fixed parts.
This reduces each pointwise lifting problem to the acyclicity test on
the indexing nerve. -/
namespace WeakUnits.Theta.Descent
open Pasting CutMaps CutMaps.Nerve Relative
variable {C : Cat} {T : Pre C} {X : Site.SetPre C} {I : Thin}
    {Y : Simp} {U V : Sub Y} {Q : Index X I}

def varies (Q : Index X I) (U V : Sub Y) : Variable X (tube I Y) :=
  ⟨domain Q U V,restricts Q U V⟩

theorem includes (Q : Index X I) (U V : Sub Y) :
    (varies Q U V).Le (varies (Index.all X I) U V) :=
  fun {_} _ {_} _ h => ⟨h.1,.inr fun _ => trivial⟩

def fixedPart (U V : Sub Y) {Z : Space} (W : Terminal.Part Z) :
    Terminal.Part (Vertical.product V.space Z) where
  holds p := U.has p.1.val ∨ W.holds p.2
  stable u p h := h.imp (fun e => U.stable (Arrow.fromOp u) e) (W.stable u p.2)

theorem test {x} (s : X.obj x) (h : Acyclic I (Q.allow s)) (U V : Sub Y) :
    Vertical.Anodyne ((varies Q U V).part (varies (Index.all X I) U V) s) := by
  intro K Z W k p
  let VZ := Vertical.product V.space Z
  let UZ := fixedPart U V W
  let pair {n} (a : Simplex I n) (r : VZ.obj n) :
      (Vertical.product (domain (Index.all X I) U V s).space Z).obj n :=
    (⟨(a,r.1.val),r.1.property,.inr fun _ => trivial⟩,r.2)
  have convert {n} (a : Simplex I n) (r : VZ.obj n)
      (g : Join.Domain (Q.allow s) UZ a r) :
      (Vertical.box ((varies Q U V).part (varies (Index.all X I) U V) s) W).holds
        (pair a r) := by
    rcases g with l|g
    · exact .inl ⟨r.1.property,.inr l⟩
    exact g.imp_left fun t => ⟨r.1.property,.inl t⟩
  let old : Join.Label (Q.allow s) UZ K :=
    ⟨fun a r g => p.val _ (convert a r g),fun u a r g => p.nat u _ (convert a r g)⟩
  obtain ⟨b,e⟩ := h k old
  refine ⟨fun r => b.val r.1.val.1 (⟨r.1.val.2,r.1.property.1⟩,r.2)
    (.inl fun _ => trivial),?_,?_⟩
  · intro m n u r
    exact b.nat u _ (⟨r.1.val.2,r.1.property.1⟩,r.2) (.inl fun _ => trivial)
  intro n r g
  suffices d : Join.Domain (Q.allow s) UZ r.1.val.1 (⟨r.1.val.2,r.1.property.1⟩,r.2) from
    (e _ _ d (.inl fun _ => trivial)).symm
  rcases g with l|t
  · exact l.2.elim (fun u => .inr (.inl u)) (fun a => .inl a)
  exact .inr (.inr t)

theorem of_injective (fib : InjectiveFibrant T) : Injective T := by
  intro X I Q ac Y U V _ a
  obtain ⟨b,h⟩ := Variable.lift (includes Q U V) (fun s => test s (ac s) U V)
    fib ⟨a.atSec,a.natural⟩
  exact ⟨⟨b.atSec,b.natural⟩,fun s t u v => (h s t u v).symm⟩

end WeakUnits.Theta.Descent
