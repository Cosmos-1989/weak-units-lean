# Strict composition and weak units in dimension four

[![Lean and Comparator](https://github.com/Cosmos-1989/weak-units-lean/actions/workflows/check.yml/badge.svg)](https://github.com/Cosmos-1989/weak-units-lean/actions/workflows/check.yml)

A partial Lean 4 formalization of [Zhenyu Sun, *Strict composition and weak
units in dimension four*, v1](https://hexagonmath.org/2612.01452v1)
([archived source and PDF](https://doi.org/10.5281/zenodo.25134091)).
The results concern occurrence orders, proper subdivisions, unary padding,
composition of four-cells and recognition of units. All numbers below refer
to this version.

**Scope.** This development does not prove the representation, localization or
pasting theorems (1.1–1.3), the full relative comparison (11.2), or Corollary
15.2. In particular it does not establish Simpson's conjecture. It proves
specific parts of the arguments, with their mathematical inputs visible in
the theorem statements. There are no axiomatic declarations of the missing
results.

## Reproduce the checks

The project uses Lean 4.37.0 and its bundled standard library. It has no
external Lake packages. Use [elan](https://github.com/leanprover/elan) and
run these commands from the project root.

```sh
lake build Solution
./scripts/audit.sh
```

The audit runs leanchecker and inspects theorem dependencies in the
`WeakUnits` namespace, including private auxiliaries. It permits only
`propext`, `Classical.choice` and `Quot.sound`.

For [Palomar](https://palomar-registry.org/how-to-submit), the independently
readable [Challenge](Challenge.lean) imports only Std. Its ten deliberate
`sorry` markers specify what a solver must prove. [Solution](Solution.lean)
exports the proof library and never imports Challenge. There are zero proof
holes in that library. A default `lake build` also builds Challenge and
therefore prints its ten expected warnings.

On Linux with bubblewrap, Python 3 and user namespaces available, run the
comparison in a fresh checkout before creating a .lake directory. From a
committed working copy, the following uses a clean archive of the commit.

```sh
work=$(mktemp -d)
git archive HEAD | tar -x -C "$work"
"$work/scripts/compare.sh"
```

The script reads [comparator.json](comparator.json) and enables the bundled
NanoDa and con-ron kernels in a temporary configuration in addition to Lean's
kernel. CI runs this check and the library audit. The release uses the
repository root, the default module names and [formalization.yaml](formalization.yaml).
A successful comparison certifies the listed Lean statements. Palomar
submission and editorial review are separate.

## The ten compared statements

Every declaration below has the prefix `WeakUnits.`. The links go to proofs.
The names in [Challenge.lean](Challenge.lean) identify their exact hypotheses.

### From planar supports to schedules

1. [Planar.simultaneous_iff](WeakUnits/Planar.lean), Lemma 2.3.
   A partition of boxes has interval supports. Boxes above one gap lie on a
   wire chain, and each wire has positive width. Given a finite schedule, the
   existence of a schedule separating each pair of blocks individually is
   equivalent to a single blockwise schedule preserving all the old internal
   orders. Touching endpoints do not count as overlapping intervals. The
   proof orders the overlaps and expands a block order into a box order.
   Constructing planar port graphs from free two-arrows and identifying
   the unique hole context are additional geometric steps.

2. [Orders.realize_chain](WeakUnits/Orders.lean), Theorem 3.2.
   Stable partitions realize a nested list of ideals as prefixes in one
   permutation preserving the precedence constraints. The initial list must
   respect the relation. Empty, repeated and full cuts are allowed. To obtain
   nonempty layers, use a strict chain of nonempty proper ideals on an
   exhaustive list of distinct occurrences.

3. [Orders.ideal_contraction](WeakUnits/Orders.lean), §4.1.
   For a strict order with an exhaustive finite linear extension and a
   comparable pair, adding one fixed minimal element bounds both the identity
   and a constant map on the poset of nonempty proper ideals. The proof
   constructs a monotone map. The comparable-pair hypothesis
   excludes antichains. The proof on nerves is described below.

### Occurrence names and observable steps

4. [Histories.linear_extension_iff](WeakUnits/Histories.lean), Theorem 3.2.
   In a connected system of histories with distinct event names, each linear
   extension of the common order on the base list occurs exactly once.
   Reversible deterministic swaps must lift both the commuting square and
   the braid hexagon with the same endpoint. The proof shortens routes
   by moving a desired inversion to the front. It proves this word argument
   directly, without importing a Coxeter theorem.

5. [Histories.history_correspondence](WeakUnits/Histories.lean), Theorem 3.2.
   Suppose swaps preserve earlier observations and competing outgoing steps
   have disjoint nonempty supports. Then forgetting the names still gives a
   bijection between observed histories and linear extensions. The proof
   distinguishes names at the first position where two histories differ.

6. [Histories.executable_iff](WeakUnits/Histories.lean), Theorem 3.2.
   An adjacent exchange can actually be performed exactly when the two
   names are incomparable. The statement quantifies over a proposed
   swapped word and produces its history. The empty history is allowed.
   Deriving the local lift and observation laws from the free three-category
   of Lemma 3.1 remains outside this model.

### Unary padding and top composition

7. [Padding.null_loop](WeakUnits/Padding.lean), Lemma 10.3.
   In the projected cut model a cut records an ideal and an integer rank.
   A flag increases rank and cannot keep the same wire unchanged. Two
   changes of heights and a common predecessor trivialize transport around
   every loop of old cuts for every invertible local system on legal padded
   slices. The proof includes reverse traversals. Heights count multiples
   of the reserve and the protected stacks are projected away. The statement
   presupposes a frame with the displayed incidence constraints. The version
   on flags is proved below. Realizing each schedule by a pure term and
   comparing the full subdivision nerves remain open here.

8. [Fibres.descent](WeakUnits/Fibres.lean), Lemma 6.1.
   Fix a boundary relation for the four directions. Suppose fillers exist
   for every permitted pair and determine an output component from the two
   input components. One pair of component-compatible evaluations for each
   typed triple and rectangle is then equivalent to the existence of a unique
   operation computing all fillers and satisfying strict associativity and
   interchange. Component relations live in each fixed boundary fibre. An
   empty fibre contributes no inputs. The criterion applies to common-output
   diagrams. [Matching](WeakUnits/Matching.lean) proves that such outputs
   exist for every match under the stated lower-dimensional laws.

### Units

9. [Units.weak_iff](WeakUnits/Units.lean), Definition 7.1.
   For a many-object multiplication associative modulo a congruence,
   idempotence and surjectivity of both translations on classes are
   equivalent to acting as the identity on both sides. Surjectivity suffices
   for this component-level statement. The paper's higher condition concerns
   equivalences of realized hom objects.

10. [Units.recognize](WeakUnits/Units.lean), Lemma 8.1.
    A multiplicative labelling inducing bijections on all hom classes lifts
    a specified unit at the image object. The weak units above it are exactly
    the arrows mapping into its class. This is local at an object, with no
    essential-surjectivity assertion about the whole category.

## Other checked results and limits

The following results belong to the solution library. The full library
audit covers them. They are outside the ten declarations in the Comparator
configuration.

* [Factorizations](WeakUnits/Factorizations.lean) completes the cut
  classification in the decorated history model of Theorem 3.2. Fix a
  nonempty history listing every event. Mark any strictly increasing list
  of internal cut positions and take the quotient by executable swaps
  within factors. The map to strict chains of nonempty proper ideals is
  bijective. The empty chain gives one factor and refinement corresponds
  precisely to inclusion of chains.
* [Subdivision](WeakUnits/Subdivision.lean) proves the contractibility
  assertion about the nerve of the poset of nonempty flags in §4.1. For
  any finite strict order with a comparable pair, it constructs a finite
  zigzag of simplicial homotopies from the identity to a constant. It does
  not require a linear extension as an input.
* [CutMaps](WeakUnits/CutMaps.lean) proves that the map on the nerves of
  nonempty flags in the projected padding model is nullhomotopic. A
  pointwise comparison on cuts need not give comparable flags. Changing
  one rank at a time gives common refinements and then simplicial prisms
  natural for every monotone reindexing.
* [Components](WeakUnits/Components.lean) proves that components of a finite
  product of reflexive graphs are the product of components, and that
  components split over a discrete base. It gives a counterexample when
  a path can change the base.
* [Globular](WeakUnits/Globular.lean) and [Matching](WeakUnits/Matching.lean)
  build the four directions over parallel pairs of three-arrows. The theorem
  `Matching.selected_products_total` derives the intermediate matches and
  shared output of every triple and rectangle, including direction 3.
  It requires the face laws, associativity and interchange of the lower
  skeleton, closure of the selection, and the fixed-fibre filler hypotheses.
* [Segal](WeakUnits/Segal.lean) derives the filler hypotheses from graphs
  of labellings and restriction maps. It needs binary spine bijectivity
  on components, surjectivity for triples and rectangles, and face identities.
  It proves strictness, the selected-boundary result and naturality.
  Constructing these diagrams from the homotopy pullback of §6 and proving
  the Segal and truncation properties of that pullback remain open.
* [Span](WeakUnits/Span.lean) and [Naturality](WeakUnits/Naturality.lean)
  handle the graph of the comparison in Proposition 12.3. Transport on
  components compatible with all three binary faces preserves the induced
  products. A bijection on each globe fibre then gives a strict graph span
  with two bijective projections. The proof also covers changes of boundary
  labels. The lower free construction and the lifting of boundary paths
  in the target remain geometric inputs.
* [Obstruction](WeakUnits/Obstruction.lean) proves the groupoid criterion
  for extensions over a connected graph. A cone exists precisely when loop
  transport is trivial. Between two cones the compatible comparison is
  unique. The proof of `factorization` uses the padded transport theorem,
  assuming a flat padded diagram and a comparison with its restriction.
  The square example has an integer obstruction of period one. The attaching
  square and the general mapping-space construction of §§9–11 are absent.
* [Translation](WeakUnits/Translation.lean) proves the selector-independence
  calculation of §14 in a category of maps, given a selector, invertible
  projections, idempotent translations and the realization triangles.
  [Examples](WeakUnits/Examples.lean) includes nonunique raw composites
  on positive boundaries and a multiplication with weak units and no strict
  left identity.
* [Localization](WeakUnits/Localization.lean) proves the group and transport
  argument of §13, including the loop correction in positive degrees. It
  takes free representatives, spans and a right comparison as inputs.
  Constructing those data, presenting spheres by finite posets and passing
  from Rezk nerves to localization all require further work.

## Sources and production

The preprint is the source of the arguments. The history proofs work directly
with local lifts of swaps, related to the word property in
[Björner and Brenti, Theorem 3.3.1](https://doi.org/10.1007/3-540-27596-7).
The subdivision argument sits in the context of
[Chanavat's pasting theorem](https://arxiv.org/abs/2603.22242v2).
The motivating question appears in [Simpson, §7](https://arxiv.org/abs/math/9810059v1).
Researchers studying polygraphs can use the history criteria without
assuming that a change of marks is globally unique. The padded cut result
isolates a separate issue for subdivisions with nontrivial loops.
No earlier formalization was imported. Priority and novelty have not been
established.

Zhenyu Sun is the paper author and project maintainer. OpenAI Codex agents
(GPT-6) wrote the Lean code and documentation, checked the statements against
the supplied text and ran the mechanical checks. Human review of this
formalization is unconfirmed. The repository is under the [MIT license](LICENSE).
The cited paper retains its [CC BY 4.0 license](https://creativecommons.org/licenses/by/4.0/).
