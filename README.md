# Strict composition and weak units in dimension four

[![Lean and Comparator](https://github.com/Cosmos-1989/weak-units-lean/actions/workflows/check.yml/badge.svg)](https://github.com/Cosmos-1989/weak-units-lean/actions/workflows/check.yml)

A partial Lean 4 formalization of [Zhenyu Sun, *Strict composition and weak
units in dimension four*, v1](https://hexagonmath.org/2612.01452v1)
([archived source and PDF](https://doi.org/10.5281/zenodo.25134091)).
The library develops the combinatorics of pasting, strict globular
resolutions, path extension, ordinary localization, relative nerves and
the multisimplicial construction in the final section. The
[short guide](RESULTS.md) points to one proof per numbered entry and
specifies what the related independent statements test. The
[full index](COVERAGE.md) records the hypotheses and supporting
declarations for the 37 main entries of v1. The
[semantic comparison](SEMANTICS.md) includes Remarks 5.3 and 9.3 as well.
The [statement and proof index](PAPER.md) links each of the 39 claims to its
Lean proposition, proof and independent comparison scope. All 39 pairs
are included in the replay of the numbered results.
The [geometry package](Geometry/Geometry.lean) proves the join and
contractibility results of §4 on ordinary geometric realizations,
detects infinite order in the fundamental group of Example 10.2 and
computes the induced isomorphisms of homotopy groups in §§13 and 15.

**The recursive source of Definition 7.1.** In [the relative category](WeakUnits/DefinitionSevenSource.lean)
a strict functor sends each weak unit to a cell equivalent to a weak unit
in the appropriate realized hom. Its DK test uses the
[ordinary category of classes and the maps of realized homs](WeakUnits/RecursiveOrdinaryDK.lean).
The [criterion on endomorphisms](WeakUnits/UnitPreimageCriterion.lean)
only asks for some preimage acting as a unit at every image object.
The [marked nerve](Geometry/Geometry/DefinitionSevenNerve.lean) is fully
faithful and detects these DK arrows.

One functor supplies the [strict representatives](Geometry/Geometry/DefinitionSevenRepresentatives.lean),
the [full localization](Geometry/Geometry/DefinitionSevenFullImage.lean)
and the [Tamsamani comparison](Geometry/Geometry/DefinitionSevenCorollary.lean).
In any ambient localization, two such representatives are equivalent
exactly when they admit a [single strict DK span](Geometry/Geometry/RecursiveVertexSpans.lean).
The [natural isomorphism](Geometry/Geometry/DefinitionSevenCylinder.lean)
with the cylinder construction extends the comparison of mapping spaces
to a [five-simplex](Geometry/Geometry/RecursiveLocalizedChain.lean).
All its edges are invertible after localizing both inputs.

**A concrete description of the arrows.** In the homotopy category, write
a map from `A` to `B` as a [strict roof](WeakUnits/StrictRoofTheorem.lean)
`A ← C → B`. Its left leg is a cellular cover. It lifts objects and then
cells with prescribed boundary, uniquely in degree four. For an
isomorphism both legs can be taken to be covers. The
[pullback](WeakUnits/DefinitionSevenPullback.lean) along such a map
has recursive weak units and computes composition.

To compare two roofs, take the strict pullback of their left legs and
restrict the two right legs to it. Their classes agree exactly when
[a single path](WeakUnits/StrictRoofPureComparison.lean) connects
the two induced labels on the entire pure nerve. The quotient is a
[localization in mathlib](Geometry/Geometry/RoofLocalization.lean).
For the corresponding statement about actual edges, fix equivalent
representatives of both endpoints in the full image once.
[AllEdgesOfTheImage](Geometry/Geometry/AllEdgesOfTheImage.lean)
gives a roof and three triangles for every edge between these endpoints.
With endpoints already given by the realization, the
[composition test](Geometry/Geometry/PureCompositionTriangles.lean)
compares the product of two roofs to the third by the same path criterion.
These statements calculate mapping classes. The comparison on higher
simplices uses the separate mapping-space theorems.

**A prescribed span of diagrams.** For Proposition 12.3,
[PrescribedSpanClasses](Geometry/Geometry/PrescribedSpanClasses.lean)
keeps the two given morphisms in the localization of the category of
diagrams. The two composites agree there after restriction along a
single strict natural span. The [top-cell extension](WeakUnits/NaturalTopComparison.lean)
uses objectwise tests over a fixed natural lower path.
The [comparison prism](Geometry/Geometry/StrictComparisonPrism.lean)
witnesses the equality before passing to components.

**Testing completeness.** In the nerve of the walking isomorphism
an `m`-simplex is a string of `m+1` zeros and ones. Restrict to the
all-zero string. [RecursiveWalkingTest](WeakUnits/RecursiveWalkingTest.lean)
proves that testing this inclusion on the horizontal axis and recursively
on every hom presheaf is equivalent to the completeness condition in the
main theorem, in any finite dimension. The proof passes through
[fixed boundary fibres](WeakUnits/CompleteByBoundary.lean).
[WalkingCompleteSpaces](Geometry/Geometry/WalkingCompleteSpaces.lean)
gives the criterion in terms of weak equivalences of simplicial mapping
spaces for the cores and the walking isomorphism.
For a multisimplicial diagram, fix the inner indices at zero and test
its outer axis. Repeat in every row. [GridWalkingModels](WeakUnits/GridWalkingModels.lean)
shows that these tests give the same category and the same weak
equivalences in Proposition 15.1.
In [the localization of all multisimplicial spaces](Geometry/Geometry/UnrestrictedGridImage.lean),
a fibrant replacement must pass these tests, including the Segal and
globularity conditions. Every positive-dimensional sphere in every top
hom must be freely nullhomotopic. [CommonRawTargets](Geometry/Geometry/CommonRawTargets.lean)
identifies this full image with the corresponding full image of Θ₄
presheaves and compares both realization functors at once.

**Allowing arbitrary presheaves.** Before imposing any fibrancy condition,
localize all simplicial presheaves on Θ₄ at objectwise weak equivalences.
[PresheafRealizationImage](Geometry/Geometry/PresheafRealizationImage.lean)
identifies the full image of the same recursive realization there.
Take any objectwise equivalent injectively fibrant replacement and check
the cores, completeness and the top fibres over parallel pairs.
[RawStrictRepresentatives](Geometry/Geometry/RawStrictRepresentatives.lean)
proves that these conditions are equivalent to the existence of one
objectwise weak equivalence from the original input to a strict realization.
The [comparison arrows](Geometry/Geometry/RawRepresentativeNaturality.lean)
can be chosen at once, with a homotopy for each natural transformation.

For a strict functor from `U` to `V`, precompose by its realization.
The [two endpoint tests](Geometry/Geometry/RealizationEndpointTest.lean)
characterize DK. On components this map must be surjective for target
`|U|` and injective for target `|V|`. The
[diagonal criterion](Geometry/Geometry/StrictTwoEndpointTest.lean)
also applies to maps of arbitrary presheaves after choosing representatives.

For a diagram of such inputs the [comparison span](Geometry/Geometry/StrictNaturalRepresentatives.lean)
is strictly natural. The left leg lifts against every monomorphism of
simplicial sets at each shape. The right leg is an objectwise weak
equivalence exactly at the eligible inputs. For a small diagram
[all possible representatives](Geometry/Geometry/AllDiagramRepresentatives.lean)
are determined up to a single span of strict, objectwise DK maps.
Intermediate diagrams in the comparison can be arbitrary presheaves.

**Representation and localization.** [CellwiseSection](WeakUnits/CellwiseSection.lean)
uses a single pair of relative functors between the intrinsic strict
source and complete Θ₄-spaces. [CellwiseRepresentation](WeakUnits/CellwiseRepresentation.lean)
evaluates the inverse functor to obtain the representative in Theorem 1.1.
Both comparisons are homotopy natural and their composites are homotopic
to the identities in the presheaf mapping spaces. Theorem 1.2 gives the
two-sided equivalence of localizations for this same pair.

**The full target in Theorems 1.1 and 1.2.** The
[change of presentation](Geometry/Geometry/WreathInclusion.lean) from the
independent problem to simplicial presheaves in Mathlib has a strict
inverse. On the original nerve the
[localization square](Geometry/Geometry/WreathFullTarget.lean) commutes
on every string of strict functors. The
[representatives](Geometry/Geometry/WreathRepresentations.lean) have
inverse maps and naturality homotopies defined on the
[standard tensor with Δ[1]](Geometry/Geometry/PresheafPaths.lean).
The [converse](Geometry/Geometry/WreathRepresentationTest.lean) identifies
existence of such a representative with zero truncation over prescribed
boundaries. The [marked completion](Geometry/Geometry/WreathMarkedChoice.lean)
detects DK by invertibility in any localization of all complete spaces.
The [comparison](Geometry/Geometry/WreathChoiceComparison.lean) takes
place inside the full subcategory. It allows both the localization model
and the realization of the marked nerve to vary.

**From diagrams to localizations.** [SegalChallenge](SegalChallenge.lean)
uses the ordinary nerve, the walking isomorphism and an extension test
relative to arbitrary simplicial subsets. For arbitrary markings, a
[localization exists](WeakUnits/ArbitraryDiagramLocalization.lean).
The same file proves that a diagram inverse pair gives an equivalence
between any two models satisfying the test. The inverse on one side only
has to work on each small diagram. The proof
[adds the arrows inverted by every test](WeakUnits/SemanticMarks.lean)
and [keeps the extension problem unchanged](WeakUnits/LocalizationClosure.lean).
The [strict comparison](WeakUnits/TestedStrictTheta.lean) then works with
four independently chosen models. The route through Θ₄ and complete grids
agrees in both directions with the direct comparison to Tamsamani objects.
The [quasicategory version](Geometry/Geometry/WreathCommonTarget.lean)
takes both comparisons into the same full subcategory.

**The two Kan extensions in §7.** [DensityChallenge](DensityChallenge.lean)
constructs the wreath category and the rectangular inclusion in every
dimension. On the positive and pure sites,
[rectangular density](WeakUnits/RectangularDensityTest.lean) compares
each value with the homotopy limit over the slice of all rectangles.
The hypothesis uses inert globes instead of rectangles. For the inclusion
of the positive maps in Θₙ, [left Kan extension](WeakUnits/PositiveKanTests.lean)
exists and preserves monomorphisms and objectwise weak equivalences.
The [proof for any choice of extension](WeakUnits/IntrinsicKanExtension.lean)
uses inverse natural transformations over the given units.

The [recursive Tamsamani comparison](Geometry/Geometry/IteratedWreathCorollary.lean)
takes this same strict source to a category built one simplicial
direction at a time from sets. After flattening, the resulting functor
is [equal](Geometry/Geometry/IteratedTupleEquations.lean) to the one
on tuples of ordinals. Its [labels](Geometry/Geometry/IteratedWreathLabels.lean)
in all five degrees are natural under strict maps. The two full targets
can be chosen independently. A single equivalence between them
respects the units from both the strict and the Tamsamani categories.

### Occurrences in a strict three-cell

[Theorem 3.2](WeakUnits/StrictOccurrenceTheorem.lean) fixes an occurrence
set for the given three-cell, including the empty set for an identity.
Every sequential history numbers that set. Its [linear extension](Geometry/Geometry/PositionRank.lean)
assigns each occurrence its position in the word. Changing the word
by squares gives a [unique renumbering](WeakUnits/ChangeHistory.lean)
that transports all the words and their cuts at once.

For a nonidentity three-cell, positive strings of factors correspond to
[flags of proper nonempty lower sets](Geometry/Geometry/StrictFactorOrder.lean).
Using any history to read the cuts gives
[the same flag](Geometry/Geometry/RecoveredIdealFlags.lean), in the same order.
The single-factor string gives the empty flag.
For both lower products in Lemma 3.3, the
[disjoint sum](Geometry/Geometry/NumberedSums.lean) and
[restriction to either input](Geometry/Geometry/NumberedSubstitution.lean)
allow the three histories to vary independently.

### Simultaneous substitution

The [independent tests](FlagChallenge.lean) use a typed initial path
and an arbitrary numbering of its successive boxes. The criterion
produces a context, unique up to exchange, for every subfamily.
Changing the representative of the context and interpreting both the
holes and the stationary boxes over another compatible signature
preserve the boundary and the exchange class.

For an actual two-arrow, the [compatibility graph](Geometry/Geometry/OccurrenceCliques.lean)
has the available labels as vertices. A set of individually valid
occurrences [has a simultaneous context](Geometry/Geometry/CliqueSubstitution.lean)
exactly when it is a clique. Its supports embed disjointly into the
finite event order, so this test also applies to an infinite supply of
labels. Any failure is [witnessed by one or two labels](Geometry/Geometry/TypedObstructions.lean).

### Recognition by the boundary tests

[RecognitionChallenge](RecognitionChallenge.lean) starts with a finite
tower of strict products. Each positive operator reads the nonempty
intervals of columns that it crosses. For a labelling in a complete
target with discrete top fibres up to homotopy, the [tests](WeakUnits/VisibleFibreTests.lean)
descend along each single column with prescribed endpoints. They
require surjectivity on components at each lower stage and bijectivity
at the last one, including the case of an initial set.

At every layer there are [identity actions](WeakUnits/VisibleRecursiveUnits.lean)
compatible with lower products. An endomorphism acts as an identity on
classes precisely when its label is in the identity component of the
fixed hom fibre. The proof identifies this condition with the two
translation tests and idempotence. [In dimension four](WeakUnits/VisibleFourRecognition.lean)
it yields the cellwise criterion of §14.

For any complete target, including targets without the truncation
condition, the [universal property](WeakUnits/VisibleUniversal.lean)
identifies the mapping space up to homotopy with a union of components
of the labelling space. A vertex belongs to this union if it preserves
membership in the component images of all shape operators. This
includes every degeneracy of a marked globe. Conversely, any
factorization up to homotopy preserves those images by naturality.
The test also [compares two labellings](WeakUnits/VisibleRecognition.lean)
by maps inverse up to a single natural homotopy in each direction.
The [rectangular comparison](WeakUnits/VisibleCoherentLabels.lean)
passes these results to arbitrary coherent labels using density.

### Comparison arrows in a localization (§§9–12)

For an injectively fibrant target, a component of the positive mapping
space determines an arrow in the ordinary localization and every arrow
arises exactly once. [MappingChallenge](MappingChallenge.lean) tests the
bijection, its value on vertices, naturality in both variables and the
existence of a weak equivalence realizing an isomorphism class.
[PositiveHomTheorem](WeakUnits/PositiveHomTheorem.lean) works on any
wide site. Its source can be nonfibrant.

[LocalizedComparisonTheorem](Geometry/Geometry/LocalizedComparisonTheorem.lean)
uses the homotopy category of any quasicategorical localization of the
pure presheaves. If the target is injective and lies in the essential
image of complete top-truncated models, a generator test on one
representative suffices for all representatives. This retains the
relative path problem with its actual boundary values.

For a small index category the two arrows may instead be given in the
localization of the functor category. [PureFamilyTargets](Geometry/Geometry/PureFamilyTargets.lean)
extends across a natural cylinder. This gives simultaneous representatives
into an injectively fibrant diagram. The component test at each index
can use a separate witness. [NaturalClassTheorem](Geometry/Geometry/NaturalClassTheorem.lean)
and [SpanClassTheorem](Geometry/Geometry/SpanClassTheorem.lean) give
the natural relative extensions and a strict span with objectwise DK
legs. [DiagramImageTheorem](Geometry/Geometry/DiagramImageTheorem.lean)
also treats the restriction of an actual diagram of complete models
by replacing it once for both arrows. Local witnesses alone do not
supply the two arrows of the localized functor category.

### Parameter families of natural homotopies

[NaturalChallenge](NaturalChallenge.lean) permits an arbitrary subobject
of the cylinder as the prescribed boundary. With this boundary held
fixed, the problem downstairs may vary throughout a parameter space.
The proof [combines two independent parameter inclusions](WeakUnits/RepeatedBoundaries.lean)
and [passes from all arrows to natural data](WeakUnits/NaturalVariableBoundary.lean).
The resulting test is [equivalent](WeakUnits/VariableMappingCriterion.lean)
to a trivial fibration of mapping spaces with that fixed boundary.

For two prescribed endpoints this gives [natural extensions](WeakUnits/NaturalUniformPaths.lean)
from the corresponding path-extension tests for each arrow. The target
diagram only needs the retraction property in the independent statement.
[In the functor category](Geometry/Geometry/NaturalMovingExtension.lean)
one may prescribe an entire family of paths on a smaller parameter
space and vary the path downstairs on the larger space. The family
extends to every arrow of the diagram with strict equality along the
inclusion. [Stable families](Geometry/Geometry/IntrinsicDiagramPrisms.lean)
include nested subdiagrams of a free tower in each of the three degrees.

### A common resolution of the section

[Lemma 13.1](WeakUnits/SingleThetaSection.lean) compares the composite
of the section and realization with the identity functor on all
complete Θ₄ models with truncated top fibres. A single natural span
suffices. At each model and each shape **both projections lift against
every subcomplex inclusion**. The span is natural in all maps of
models. Its fillers need only exist separately at each shape.

The [path construction](WeakUnits/PathSpanObject.lean) joins two
objects over a third by retaining the path between their images.
[Extension at both ends](WeakUnits/PathSpanFill.lean) keeps the result
in the original category of models. [Two-ended lifting](WeakUnits/PathSpanLeftLifts.lean)
and the [mapping path factorization](WeakUnits/MappingPathLifts.lean)
give the required projections. The [resolution argument](WeakUnits/PathSpanResolutions.lean)
works for arbitrary index categories, including the entire category of
models, and applies in every finite dimension.

In [Mathlib simplicial presheaves](Geometry/Geometry/WreathResolutionTheorem.lean)
this holds for **every** realization with the marked mapping property.
Both natural projections are objectwise Kan–Quillen trivial fibrations.
After geometric realization, [each projection](Geometry/Geometry/WreathProjectionSpaces.lean)
admits a section and a deformation over its base, stationary on that
section. These persist after any continuous base change. In particular
the spaces of continuous lifts of prescribed parameter families are
contractible.

The default [StrictThetaChallenge](StrictThetaChallenge.lean) states both
results together on the iterated wreath category Θ₄. Its source uses the
intrinsic tests of §14. Its target uses [inert globe inclusions](WeakUnits/ThetaTestShapes.lean),
[axis completeness](WeakUnits/ThetaAxisTests.lean) and
[iterated hom fibres](WeakUnits/ThetaTopTests.lean). The proof of
[strict_theta](WeakUnits/ThetaPresentation.lean) identifies this definition
with the recursive model. It supplies functors detecting weak equivalences,
comparisons on every small source diagram and inverse maps on the target
natural up to homotopy. The [labels](WeakUnits/DirectGlobeLabels.lean)
land in the iterated hom fibres over the specified endpoints. In
dimensions zero through three their components are exactly the
intrinsic equivalence classes. In dimension four the labels give a
bijection from the original set of cells to the components. The
[construction](WeakUnits/CanonicalGlobeLabels.lean) uses a pointwise
equivalence at each stage. All five labellings are
[strictly natural](WeakUnits/GlobeLabelNaturality.lean) for the
same forward functor. The inverse and naturality homotopies each
use [one cylinder](WeakUnits/PresheafIntervals.lean) simultaneous
over all Θ₄-shapes.

In every finite dimension,
[ThetaGridChallenge](ThetaGridChallenge.lean) gives the two relative
functors and the three natural weak equivalences comparing this target
with the complete n-fold model. See [ThetaToGrid](WeakUnits/ThetaToGrid.lean)
and [DirectThetaLocalization](WeakUnits/DirectThetaLocalization.lean).
[WreathRealization](WeakUnits/WreathRealization.lean) gives the concrete
functors, preserving the realization on objects and maps.
[WreathRepresentatives](WeakUnits/WreathRepresentatives.lean) compares
the strict inverse with the input through presheaf homotopies.
[DirectThetaPresentation](Geometry/Geometry/DirectThetaPresentation.lean)
includes these families and the universal properties for the same pair
in a single theorem, `Localization.Wreath.joint`.

[LabelledCylinderPresentation](Geometry/Geometry/LabelledCylinderPresentation.lean)
uses the mapping-cylinder realization and its chosen inverse. The
[labels of the representative](Geometry/Geometry/RepresentativeCellLabels.lean)
lie in the original complete target. Each map of targets induces a
[single path](Geometry/Geometry/InputLabelNaturality.lean) in the full
space of positive labellings between the two composites.

In every finite dimension, [ExactCells](Geometry/Geometry/AllCellComponents.lean)
recovers the intrinsic quotient of parallel cells as the path components
of the topological fibre over the two specified labels. This classification
is equivalent to the original coverage test. It holds for
[every strict representative](Geometry/Geometry/RectangularCellComponents.lean)
of a covered coherent rectangular labelling. At the top degree the
[deformation](Geometry/Geometry/TopCellCentres.lean) fixes the named
vertex of each component throughout the interval. For a commuting
square the [map on fibres](Geometry/Geometry/BoundaryClassMaps.lean)
is the restriction of the ambient continuous map.
[BoundaryGroupMaps](Geometry/Geometry/BoundaryGroupMaps.lean) detects
the Dwyer–Kan condition using these maps, either by bijections on path
components at all levels or by homotopy equivalences. The same maps
induce isomorphisms of positive homotopy groups at every basepoint.
[CylinderBoundaryMaps](Geometry/Geometry/CylinderBoundaryMaps.lean)
applies these tests to the completed cylinder functor.

[IndependentCylinderTheorem](Geometry/Geometry/IndependentCylinderTheorem.lean)
fixes the two witnesses in the default statement. They are the completed
mapping-cylinder functor on the marked positive nerve and the strict
section of the original Θ₄ target. Each of the five label maps is the
restriction of the same left Kan unit followed by the cylinder inclusion
and completion.

More generally, [UniversalRealization](WeakUnits/UniversalRealization.lean)
starts with a functor to complete Segal spaces, a natural marked
labelling and the mapping-space property of Proposition 7.4.
[Truncation](WeakUnits/UniversalRealization.lean), [detection of weak
equivalences](WeakUnits/UniversalRealizationMaps.lean) and
[uniqueness of the induced labels](WeakUnits/UniversalLabels.lean)
follow. [UniversalLocalizations](Geometry/Geometry/UniversalLocalizations.lean)
uses the same strict inverse for every such functor.

On any small diagram, take the homotopy end over its twisted arrow
category of the spaces of comparisons with the specified positive
restriction. [CoherentUniversalTheorem](WeakUnits/CoherentUniversalTheorem.lean)
proves this end acyclic and gives homotopy-commutative squares fixed
on the positive labels. Its [realization](Geometry/Geometry/UniversalEndRealization.lean)
is contractible. Every arrow evaluation and every restriction of the
index is a homotopy equivalence. In the cylinder case, the contraction
[fixes the strict comparison](Geometry/Geometry/CoherentCentres.lean).

For [Corollary 15.2](Geometry/Geometry/UniformCorollary.lean), compose
this same realization with the [explicit grid comparison](WeakUnits/GridBridge.lean)
and Tamsamani discretization. [ComparisonOnTuples](WeakUnits/ComparisonOnTuples.lean)
identifies both functors in the original presentation before localization.
The [triangles](Geometry/Geometry/TwoLocalizationTriangles.lean)
commute up to natural equivalence for any choices of the localization
models and induced functors. In every finite dimension
[RectangleRestriction](WeakUnits/RectangleRestriction.lean) follows
successive homs over specified pairs in both directions. On the Θ
side the comparison restricts the original map on the suspended
rectangles. Starting on the grid, match the endpoint components and
transport to the specified vertices at each step.
[GridFibreEquivalence](Geometry/Geometry/GridFibreEquivalence.lean) and
[GridFibreNaturality](Geometry/Geometry/GridFibreNaturality.lean)
prove closedness of the realized inclusions and commutativity on
path components and on all positive homotopy groups, with the
basepoint identifications induced by the square.

The [boundary bijection](WeakUnits/BoundaryBijection.lean) matches
the entire chain of chosen pairs in a grid with the corresponding
chain in its Tamsamani discretization. It is
[natural in grid maps](WeakUnits/DiscreteNaturality.lean).
[HomInclusions](WeakUnits/HomInclusions.lean) tracks individual
representatives into the ambient diagram. At the last stage,
[DiscreteBoundaryTheorem](Geometry/Geometry/DiscreteBoundaryTheorem.lean)
identifies the actual set of top cells, with its discrete topology,
with the path components of either realized hom. Both projections
admit deformations fixing any prescribed family of vertex
representatives. They have contractible spaces of lifts over arbitrary
parameter spaces. [DiscreteCylinderTheorem](Geometry/Geometry/DiscreteCylinderTheorem.lean)
applies the comparison to the original arrows of the strict source.
For each boundary the induced map of top cells is bijective exactly
when the corresponding realized map is a weak homotopy equivalence.

[PresentationChallenge](PresentationChallenge.lean) states a joint version
of Theorems 1.1 and 1.2 for complete four-fold spaces. It specifies the
categories, both relative functors up to existence, reflection of weak
equivalences, diagram comparisons and pointwise homotopies.
[FourPresentation](WeakUnits/FourPresentation.lean) constructs the data.
[PresentationLocalization](WeakUnits/PresentationLocalization.lean) proves
the two localization results from them. The configuration is
[comparator/presentation.json](comparator/presentation.json).

**Pasting.** [ComputadChallenge](ComputadChallenge.lean) states Theorem 1.3
in dimensions one through three, allowing any choice of the previous
free strict skeleton. [ComputadSpecification](WeakUnits/ComputadSpecification.lean)
constructs the sites, globes and extensions. The same statement file
includes Proposition 4.3 on all subdivisions of a fixed principal arrow
and the dimension and unique collapse tests of Lemma 5.2. The fourth
statement tests projection along each adjacent pair of sites. The
fifth uses the same three universal properties to test unique lifting
of active maps and detection of nondegenerate labels.
It also asks for simultaneous natural extensions with prescribed
parameters in every local target. See
[comparator/computad.json](comparator/computad.json) for the selection.

**A comparison of both models.** [CorollaryChallenge](CorollaryChallenge.lean)
states the two diagram comparisons of Corollary 15.2 in one file using
only Std. It defines the strict source by the cellwise criterion of §14
and the Tamsamani target by its recursive Segal maps at every tuple of
vertices. [AlgebraicComparison](WeakUnits/AlgebraicComparison.lean)
constructs both relative functors. [CellwiseLocalization](WeakUnits/CellwiseLocalization.lean)
derives the two localization conclusions for a single forward functor.
The second statement, [labelled_corollary](WeakUnits/DiscreteComparison.lean),
requires strict naturality of all five label maps. The labels detect
the intrinsic equivalence relation over each pair of prescribed faces,
hit every object class, and give bijections in degree four. Both
functors detect weak equivalences. Comparing two diagrams on either
side, or one on each side, reduces to finding one common strict
refinement. See [comparator/corollary.json](comparator/corollary.json).

[StrictLabelAction](WeakUnits/StrictLabelAction.lean) proves the five
squares by following each original map through the endpoint fibres.
[LabelledTupleCorollary](Geometry/Geometry/LabelledTupleCorollary.lean)
gives the result for the same pair of functors used for both
localizations. In every degree below four the intrinsic quotient and
the Tamsamani object classes both classify the path components of
the realized Θ hom. In degree four the projection to the discrete
cell set has a deformation fixing all the original named vertices
simultaneously.

**The comparison in every finite dimension.** [FoldedChallenge](FoldedChallenge.lean)
states the four natural transformations of Proposition 15.1. Its target
is defined directly on the product of simplex categories. A
[single resolution](WeakUnits/FoldedPathSpans.lean) by two natural
objectwise trivial fibrations detects zigzags in this target.
[The comparison on diagrams](WeakUnits/FoldedDiagramResolutions.lean)
holds over any relative index. Two diagrams of Tamsamani sets admit
a zigzag precisely when their completions admit a common resolution.
This test also compares two diagrams of complete models, or a diagram
of sets with a diagram of spaces.
[IteratedResolutionTheorem](Geometry/Geometry/IteratedResolutionTheorem.lean)
gives all three tests for the actual recursive set model and
multisimplicial spaces in Mathlib. Both projections have a section
and a deformation over their base after geometric realization at any
tuple. The [parameter statement](Geometry/Geometry/MultisimplicialSpans.lean)
includes pullback along arbitrary continuous maps.
[DirectLocalization](WeakUnits/DirectLocalization.lean) deduces equivalences
of both localizations, with the prescribed inverse, and equivalences on
the relative nerves before completion. The configuration is
[comparator/folded.json](comparator/folded.json).

**Scope.** [Pasting in dimensions 1–3](WeakUnits/PastingAfterReflection.lean)
holds for every choice of the three pushouts on Θ₄, both on mapping
spaces and after Segal or complete Segal replacement.
The [fixed-boundary construction](WeakUnits/AssignedTheorem.lean) produces
a strict Segal set presheaf with the required top-cell sets.
[Strict nerve recognition](WeakUnits/StrictNerve.lean) gives the ambient
category, and [GeneratingTower](WeakUnits/GeneratingTower.lean) constructs
the labelled free computad used as its lower skeleton.
[GlobeCoverage](WeakUnits/GlobeCoverage.lean) constructs a nonunital
globular four-category from the target and proves coverage on every
prescribed boundary. [RectangularComparison](WeakUnits/RectangularComparison.lean)
realizes these labels by a single span of semisimplicial diagrams.
[StrictRecognitionData](WeakUnits/StrictRecognitionData.lean) makes the label
strict on the positive site. For a complete target,
[RepresentativeUnits](WeakUnits/RepresentativeUnits.lean) proves the
existence of identity classes in the four ordinary truncation tests.
[CoherentRepresentative](WeakUnits/CoherentRepresentative.lean) proves
compatibility of these classes with lower products.
[AllTranslations](WeakUnits/AllTranslations.lean) identifies their action
on the target hom diagrams.
[CompleteReflector](WeakUnits/CompleteReflector.lean) constructs complete
Segal replacement on every Θₙ.
[Representation](WeakUnits/Representation.lean) proves the representation
statement of Theorem 1.1 in the marked mapping-space model of §7. For every
complete Segal Θ₄-space with 0-truncated top fibres, the selected strict
four-category has recursive weak units and its completed realization is
homotopy equivalent to the target. [FiniteMapping](WeakUnits/FiniteMapping.lean)
proves the realization and mapping-space results of Proposition 7.4
for recursive sources in every finite dimension in this marked Θ model.
[GlobularRecognition](WeakUnits/GlobularRecognition.lean) proves Lemma 8.1
for coherent rectangular labellings, including
[labellings given by spans](WeakUnits/SpanRecognition.lean).
[SectionNine](WeakUnits/SectionNine.lean) identifies the rectangular
hypothesis with the five component tests on the pure site in dimension
four. The comparison to external models of enriched categories is
outside this result.
[SectionLemma](WeakUnits/SectionLemma.lean) constructs the relative functor
Q and the global comparison of §13 for its chosen positive nerves.
[NativeRepresentative](WeakUnits/NativeRepresentative.lean) verifies
the four canonical hom comparisons for these representatives.
[NativeRelative](WeakUnits/NativeRelative.lean) gives a relative section
of the realization on the full subcategory satisfying those comparisons.
[InnerSegalCompletion](WeakUnits/InnerSegalCompletion.lean) proves that
the completion unit preserves the hom diagrams of a Segal fibrant input
that is complete in every inner direction.
[RectangularUnitalization](WeakUnits/RectangularUnitalization.lean) proves
unitalization and completion starting with a rectangular Segal diagram
with discrete objects and weak units witnessed by families of triangles.
[RecursiveHoms](WeakUnits/RecursiveHoms.lean) constructs such a target
for one step of the weak-unit recursion and compares every realized hom
with the mapping object in that target.
[RecursiveSource](WeakUnits/RecursiveSource.lean) starts with the two
conditions on each layer, preservation of lower units by composition
and existence of a weak unit at each object. It derives the four hom
comparisons without assuming them. [RecursiveSection](WeakUnits/RecursiveSection.lean)
identifies this class with the source of the relative functor above.
[FoldComparison](WeakUnits/FoldComparison.lean) and
[FoldedTruncation](WeakUnits/FoldedTruncation.lean) compare complete Θₙ
and complete n-fold models in every dimension, including the condition
on top homs. [FoldedSection](WeakUnits/FoldedSection.lean) transfers the
representation and relative section to complete four-fold targets.
[TamTwoSided](WeakUnits/TamTwoSided.lean) and
[TamNerveEquivalence](WeakUnits/TamNerveEquivalence.lean) give the two
relative functors of Proposition 15.1, equivalences of ordinary
localizations and homotopy inverse maps of the entire relative Rezk
nerves. [RezkLocalization](WeakUnits/RezkLocalization.lean) proves the
localization property of their complete Segal reflections by testing
the full mapping spaces into arbitrary complete Segal spaces.
[TamFourSection](WeakUnits/TamFourSection.lean) supplies the composite
to the Tamsamani model and a section up to natural weak equivalence.
[PointResolutions](WeakUnits/PointResolutions.lean) and
[ThreeIntrinsic](WeakUnits/ThreeIntrinsic.lean) give the cellwise
translation test in all four ambient dimensions, including existence of
the three-dimensional selector. [IntrinsicRecovery](WeakUnits/IntrinsicRecovery.lean)
proves that the four tests on cells characterize the recursive source.

[WalkingPointChallenge](WalkingPointChallenge.lean) states eight results
on §§7 and 14 entirely in cells. [PointTerminal](WeakUnits/PointTerminal.lean)
gives the unique projection to the terminal tower.
[WalkingModel](WeakUnits/WalkingModel.lean) gives a section of evaluation
for heights at most three with exactly as many directions as the height.
[PointEvaluation](WeakUnits/PointEvaluation.lean) identifies all maps out
of this object with pairs consisting of an object and a selector.
[WalkingProjection](WeakUnits/WalkingProjection.lean) proves the projection
is a DK equivalence in every finite dimension.
[LocalizedPoint](Geometry/Geometry/LocalizedPoint.lean) proves the image
of the walking point terminal in any ordinary localization at those maps.
[StrictPointSelection](WeakUnits/StrictPointSelection.lean) builds an
actual strict map from the walking point, with its proof of preservation
of all weak units. [CellSelectors](WeakUnits/CellSelectors.lean)
identifies the recursive realization test with idempotence up to
equivalence and the two Dwyer–Kan tests. The quantifiers range over
**all** strict unit-preserving selectors. Only the inner hypotheses
enter this identification.
[ActionsChallenge](ActionsChallenge.lean) checks both strict
functors on products with the walking point. The equations in
[StrictProductEquations](WeakUnits/StrictProductEquations.lean)
determine the product, composition and pairing on every layer.
The [two projections](WeakUnits/StrictActionProducts.lean) are
DK equivalences and admit lifts over all prescribed boundaries.
The actions preserve units before imposing any outer unit test.
[StrictActionQuantifiers](WeakUnits/StrictActionQuantifiers.lean)
identifies the two DK tests together with idempotence up to
equivalence with the recursive test for any choice of selector.
[NativeSelectorTheorem](WeakUnits/NativeSelectorTheorem.lean) applies it
to each globular category of dimension one through four, with both
translations expressed as composites of strict maps.
If just one choice passes at an object,
[IntrinsicChoice](WeakUnits/IntrinsicChoice.lean) determines every passing
choice there by its class in the ordinary truncation.

[CellularTower](WeakUnits/CellularTower.lean) iterates the test down to
sets and bijections. It also tests preservation of lower units by every
binary operation. [CellSourceIso](WeakUnits/CellSourceIso.lean) gives a
strict isomorphism of relative categories through dimension four, preserving
the underlying cells and maps. [IntrinsicLocalization](Geometry/Geometry/IntrinsicLocalization.lean)
transports this isomorphism through localization for each of these
dimensions. In dimension four this gives the comparisons with Θ₄,
four-fold and Tamsamani targets.

**Realized composition in Definition 7.1.** In every finite dimension,
[TowerProduct](WeakUnits/TowerProduct.lean) constructs the strict product
over specified boundaries. [UnitPairing](WeakUnits/UnitPairing.lean)
proves its universal property for unit-preserving functors.
[ProductNerveIso](WeakUnits/ProductNerveIso.lean) splits a labelling of
any positive shape into two labellings, preserving and reflecting marks.
[ProductRealization](WeakUnits/ProductRealization.lean) identifies the
pair of realized projections as a pointwise homotopy equivalence.
[CompositionTriangles](WeakUnits/CompositionTriangles.lean) compares
the realization of that product to the triangle space. All three
edges agree with the strict functors, including the composite edge.

[DefinitionSeven](WeakUnits/DefinitionSeven.lean) gives the recursive
object test, essential surjectivity and the realized hom tests.
[FunctorialMaps](WeakUnits/FunctorialMaps.lean) tests preservation up to
equivalence at every layer. [FunctorialSource](WeakUnits/FunctorialSource.lean)
identifies these objects, arrows and weak equivalences in the source
of Proposition 7.4. [StrictSelectorCriterion](WeakUnits/StrictSelectorCriterion.lean)
proves Proposition 14.2 for the displayed composites of strict functors
in four directions. [SingleTranslation](WeakUnits/SingleTranslation.lean)
identifies the DK condition on each individual composite with the
corresponding realized translation being an equivalence.
[RealizedSelector](Geometry/Geometry/RealizedSelector.lean) gives the
homotopies of continuous maps on geometric realizations.

**Two consequences with an existence hypothesis.** Suppose one selector at
`x` passes. For another candidate `q` at the same object, require
`q · q ≃ q`. [EndomorphismCriterion](WeakUnits/EndomorphismCriterion.lean)
shows that it suffices to test just the left strict composite at
`y = x`, or just the right one. [CellCancellation](WeakUnits/CellCancellation.lean)
reduces either test to injectivity of multiplication by `q` on the
ordinary endomorphism classes. If `p` is the known unit, then
`q · q ≃ q ≃ q · p`, so left cancellation gives `q ≃ p`.
[GeometricTranslations](Geometry/Geometry/GeometricTranslations.lean)
proves the corresponding result on path components of the realized
endomorphism space. The test for **existence** in Proposition 14.2
still uses both translations for every `y`.

[PureReplacement](WeakUnits/PureReplacement.lean) establishes the
binary Segal equivalence in Lemma 12.2.
[InertBinaryTheorem](Geometry/Geometry/InertBinaryTheorem.lean)
tests the inclusion of a subfunctor of the Mathlib Yoneda presheaf on
the pure site. Its domain is the core together with all lower
sections. For every simplicial monomorphism, compatible families
extend into any injectively fibrant Segal diagram. The derived
version gives a functorial resolution for an arbitrary Segal diagram.

[BinaryShapeSquares](Geometry/Geometry/BinaryShapeSquares.lean) proves
that the two input globes form a pushout over the target and source
copies of the common *i*-globe. The square is also a pullback in Θ,
the positive subcategory and the pure site. For any such pushout,
[YonedaBinaryIntersection](Geometry/Geometry/YonedaBinaryIntersection.lean)
computes the intersection of the two images in the representable.
[BinaryRegionEquality](Geometry/Geometry/BinaryRegionEquality.lean)
shows that adjoining all lower sections to those images gives exactly
the subfunctor in the lemma. [BinaryPushoutTheorem](Geometry/Geometry/BinaryPushoutTheorem.lean)
then proves the extension test on this union, including the case of
Mathlib's chosen pushout.

Given the comparison on the
lower nerve, [MatchingLower](WeakUnits/MatchingLower.lean) constructs
the strict middle presheaf and proves the fixed-boundary projection
test in the last degree. [PairedTowerCoverage](WeakUnits/PairedTowerCoverage.lean)
constructs the lower comparison itself on arbitrary small diagrams and
proves surjectivity over every prescribed lower boundary.
[DiagramStrictSpan](WeakUnits/DiagramStrictSpan.lean) proves the span
of Proposition 12.3 in the recursive relative category, given the common
diagram and the component tests on its two natural labellings.
[LoopObstruction](WeakUnits/LoopObstruction.lean) proves the loop
criterion for a coherent limit over a 1-type. [NaturalPaths](WeakUnits/NaturalPaths.lean)
derives strict natural extensions from the extension property for each
arrow of the index category. [NaturalComparison](WeakUnits/NaturalComparison.lean)
supplies this property in all three degrees of Lemma 12.1.
[WordPathTheorem](WeakUnits/WordPathTheorem.lean) and
[FreeThreeComparison](WeakUnits/FreeThreeComparison.lean) prove relative
comparison in degrees one and three, including factor-closed families.
[HorizontalComparison](WeakUnits/HorizontalComparison.lean) also
proves the relative lifting step for all words admitting a horizontal product.
[BranchComparison](WeakUnits/BranchComparison.lean) proves the same
comparison in degree two on the subpresheaf of words with at most one branch.
[SquareNerve](WeakUnits/SquareNerve.lean) computes a nonzero integral
first homology class of the actual presentation nerve in Example 10.2.
[SquarePadding](WeakUnits/SquarePadding.lean) proves its image vanishes.
[AllArmsPadding](WeakUnits/AllArmsPadding.lean) proves Lemma 10.3
with the paper's minimum over all exterior arms and a linear height bound.
[SquareOptimal](WeakUnits/SquareOptimal.lean) applies the same construction
to the integral obstruction. [ComparisonForStrictMaps](WeakUnits/ComparisonForStrictMaps.lean)
uses that theorem to settle the general case in degree two. Its inputs
are the two strict maps, the common complete target with its replacement,
and the degree-two and degree-three rectangular fibre conditions from
recognition. [RelativeComparison](WeakUnits/RelativeComparison.lean)
gives contractions for all three degrees of Theorem 11.2 in the pure
nerve model. [RealizedCoverage](WeakUnits/RealizedCoverage.lean) gives
the natural span on every small diagram in the proof of Theorem 1.2.
[SmallDiagramTests](WeakUnits/SmallDiagramTests.lean) and
[OrdinaryFourComparison](WeakUnits/OrdinaryFourComparison.lean) give
equivalences of ordinary localizations, including Corollary 15.2 at
this level. [NerveVerticalEquivalence](WeakUnits/NerveVerticalEquivalence.lean)
gives trivial fibrations after Kan replacement, jointly and in every
horizontal degree. [SphericalComparison](WeakUnits/SphericalComparison.lean)
gives the induced bijections on all based simplicial homotopy sets.
[ClassifyingComparisons](Geometry/Geometry/ClassifyingComparisons.lean)
also proves homotopy equivalences and isomorphisms on Mathlib homotopy
groups in every horizontal degree of the classifying diagrams.
[StandardComparisons](Geometry/Geometry/StandardComparisons.lean)
gives these conclusions for the actual nerves of Mathlib functor
categories and the ordinary equivalences for Mathlib localizations.
[CompletedComparisons](WeakUnits/CompletedComparisons.lean) proves the
comparisons on the complete Segal spaces generated by the relative
nerves. [LocalizationComparisons](WeakUnits/LocalizationComparisons.lean)
proves equivalences for arbitrary complete Segal presentations of
these localizations, using the full spaces of functors inverting the
marked arrows.
The [statement map](formalization.yaml)
records which hypotheses and conclusions have been adapted. No missing
theorem of the paper is declared as an axiom.

## Reproduce the checks

The core library uses Lean 4.37.0 and its bundled standard library. It has no
external Lake packages. Use [elan](https://github.com/leanprover/elan) and
run these commands from the project root.

```sh
lake build Solution
./scripts/audit.sh
```

The [submission checks](scripts/check-submission.rb) use Ruby's standard
library. Run `ruby scripts/check-submission.rb` for a quick check of the
metadata, the source sizes and headers, and the list of selected theorems.
CI runs this check before building the geometry package. It does not run
the registry's own rendering or editorial checks.

The audit runs leanchecker and inspects the dependencies of theorems
and definitions by their defining modules, including private auxiliaries
and generated equations in other namespaces. It checks that Solution
imports every proof module in the root library.
It counts the compiler-generated unsafe `ctorIdx._impl` tag readers separately
and checks their associated safe definitions. The permitted axioms are
`propext`, `Classical.choice` and `Quot.sound`.

The separate [Geometry](Geometry/lakefile.toml) package depends on the core
by relative path and on Mathlib v4.37.0, pinned in its own Lake manifest.
Run its checks from the repository root with

```sh
./Geometry/audit.sh --cache
```

This command downloads the Mathlib cache for the imports in use, builds
the package, runs leanchecker and audits both definitions and theorems
in every module of Geometry. It also checks that the aggregate import
reaches every source module. For every link in the 37 numbered rows of
[COVERAGE.md](COVERAGE.md), Lean verifies the declaration kind, full name
and defining module. For example, it checks the two separate isomorphisms
in Lemma 4.1 and all three cases of Proposition 4.3.
Omit `--cache` with an existing build. Geometry has its own CI job.

To replay the principal results of the paper, run

```sh
./Geometry/audit.sh --results
```

The geometry job combines `--cache` with `--results`. Lean resolves the 37
entries in [the guide](RESULTS.md) to 39 declarations. Lemmas 4.1 and 4.2
each have separate declarations for two-arrows and three-arrows. The
[replay script](Geometry/compare.py) includes these 39 and every supporting
declaration named in the full index. It exports their dependency closure,
reads back the selected names and checks the axiom list.
It then passes the same temporary export to con-ron in verified mode,
Nanoda and leanchecker. This checks the actual library declarations.
The independent statement comparisons below check the selected types as well.

### From small diagrams to localization

The [independent statement](Geometry/QuasicategoryChallenge.lean) works
with Mathlib simplicial sets. For each quasicategory T, restriction
identifies the functor quasicategory into T with the full simplicial
subcategory of diagrams inverting the weak arrows. The comparison uses
the same two functors for ordinary localization.

* [The diagram criterion](Geometry/Geometry/DiagramLocalizationCriterion.lean)
  assumes a zigzag for each small relative diagram on the source and
  one global zigzag on the target. It constructs localization squares
  commuting strictly in one model and compares all pairs of extensions
  in arbitrary models. The [prism proof](WeakUnits/MultiplicativeDiagrams.lean)
  uses only composition of weak arrows. Identities are needed for the
  localization maps.
* For Mathlib localizer morphisms start with
  [from_localizers](Geometry/Geometry/LocalizerComparisonCriterion.lean).
  The [change of conventions](Geometry/Geometry/LocalizerDiagramEquivalence.lean)
  preserves and reflects the hypotheses.
  [Intermediate diagrams](Geometry/Geometry/IntermediateDiagrams.lean)
  automatically preserve the markings under two out of three. Once a
  zigzag of relative diagrams is given, this extra condition drops out.
  [Arbitrary models](Geometry/Geometry/LocalizerModelIndependence.lean)
  admit lifts unique up to invertible natural transformation.
* The [four diagram tests](Geometry/Geometry/SelectedDiagramConsequences.lean)
  supply the particular functors for the cellwise, wreath, grid and
  Tamsamani models. The [recursive applications](Geometry/Geometry/DiagramCriterionApplications.lean)
  use Definition 7.1 and the iterated category of sets. In Corollary 15.2
  the forward composite begins with the realization of Theorem 1.2.

### Geometric and localization comparisons

The [concrete comparisons](Geometry/Geometry/ConcreteLocalizations.lean)
construct both functors. They give localization squares commuting strictly for
one pair of models. With arbitrary localization maps both functors extend,
and every such pair of extensions is inverse up to invertible transformation.
The Mathlib equivalence of ordinary localizations uses the same functors.

| Independent statement | Configuration inside the repository | Conclusions |
| --- | --- | --- |
| [General criterion](Geometry/QuasicategoryChallenge.lean) | [Geometry/comparator.json](Geometry/comparator.json) | Three results on diagrams and localizers |
| [Strict models and Θ₄](Geometry/ThetaLocalizationChallenge.lean) | [Theta comparison](Geometry/comparator/theta_localization.json) | Representation, globe labels, the natural section, localization and the ambient full target |
| [Tamsamani in dimension n](Geometry/TupleLocalizationChallenge.lean) | [Tuple comparison](Geometry/comparator/tuple_localization.json) | The two localizations, the ambient full target and all four natural comparison maps |
| [Strict and Tamsamani models](Geometry/CorollaryLocalizationChallenge.lean) | [Corollary](Geometry/comparator/corollary_localization.json) | One labelled pair for both equivalences in dimension four |
| [Theorem 1.3](Geometry/AttachmentSpaceChallenge.lean) | [attachment_space](Geometry/comparator/attachment_space.json) | Three stages of attachment on Θ₄ |
| [Lemma 4.1](Geometry/SubdivisionDiagramChallenge.lean) | [subdivision_diagram](Geometry/comparator/subdivision_diagram.json) | Subdivision diagrams |
| [Lemma 4.2](Geometry/SubdivisionSpaceChallenge.lean) | [subdivision_space](Geometry/comparator/subdivision_space.json) | Realization of the punctured diagram |
| [Proposition 4.3](Geometry/ProperNerveChallenge.lean) | [proper_nerve](Geometry/comparator/proper_nerve.json) | Contractibility of proper subdivisions |
| [Lemma 5.1](Geometry/ProperSupportChallenge.lean) | [proper_support](Geometry/comparator/proper_support.json) | Proper inert supports on Θₙ |
| [Lemma 7.2](Geometry/DerivedDensityChallenge.lean) | [derived_density](Geometry/comparator/derived_density.json) | Derived density on both sites |
| [Lemma 7.3](Geometry/DerivedExtensionChallenge.lean) | [derived_extension](Geometry/comparator/derived_extension.json) | Derived positive extension |
| [Proposition 7.4](Geometry/MarkedSpaceChallenge.lean) | [marked_space](Geometry/comparator/marked_space.json) | Marked mapping spaces and DK detection |
| [Lemma 8.1](Geometry/RecognitionSpaceChallenge.lean) | [recognition_space](Geometry/comparator/recognition_space.json) | Coherent rectangular labels |
| [Lemma 9.1](Geometry/ConnectedSpaceChallenge.lean) | [connected_space](Geometry/comparator/connected_space.json) | Connectivity of punctured presentations |
| [Lemma 9.2 and Remark 9.3](Geometry/ObstructionSpaceChallenge.lean) | [obstruction_space](Geometry/comparator/obstruction_space.json) | Path extension and obstruction |
| [Lemmas 10.1 and 10.4](Geometry/PlanarSpaceChallenge.lean) | [planar_space](Geometry/comparator/planar_space.json) | Horizontal splitting and vertical strings and small diagrams |
| [Example 10.2](Geometry/SquareHomologyChallenge.lean) | [square_homology](Geometry/comparator/square_homology.json) | The square cycle in integral homology |
| [Lemma 10.3](Geometry/PaddingSpaceChallenge.lean) | [padding_space](Geometry/comparator/padding_space.json) | Padding and nullhomotopy |
| [Theorem 11.2 and Lemma 12.1](Geometry/RelativeSpaceChallenge.lean) | [relative_space](Geometry/comparator/relative_space.json) | Relative and natural extension spaces |
| [Lemma 12.2](Geometry/BinarySpaceChallenge.lean) | [binary_space](Geometry/comparator/binary_space.json) | Binary pure globes and Segal equivalence |
| [Proposition 12.3](Geometry/DiagramSpanChallenge.lean) | [diagram_span](Geometry/comparator/diagram_span.json) | Strict natural spans for two comparisons |

For these twenty-one configurations use project path `Geometry` and
[metadata path](Geometry/formalization.yaml) `Geometry/formalization.yaml`.
The 34 statement holes occur only in the independent statement files.
The tests for Proposition 7.4 and Lemma 8.1 each include the same three
strict nerve identities. The package thus checks 31 distinct declarations.
Of its 21 independent statement files, 19 exceed the suggested 300 lines or 32 KiB.
All are within the hard source limits. The rendered page size is checked
by Palomar separately.
The [solution](Geometry/QuasicategorySolution.lean) imports the proof library.

The [prescribed comparison](Geometry/Geometry/RecursiveSection.lean)
restricts the common resolution to each diagram. It identifies a strict
DK span with a span of objectwise trivial fibrations on realizations.
The [recursive diagram extension](Geometry/Geometry/RecursiveDiagramExtension.lean)
starts with two given maps to a common fibrant diagram and supplies the
homotopy between their pullbacks to the middle diagram.

On Linux with bubblewrap, after the geometry audit in a clean checkout,
run `python3 Geometry/compare.py`. This builds the statements and solution,
exports the dependencies for each configuration separately and passes the exports to Lake
Comparator, including con-ron and NanoDa. CI uses the same Mathlib
cache for both builds. Palomar performs its own canonical build.

### Root selections

The root project has fifty-two independent statement files for [Palomar](https://palomar-registry.org/how-to-submit).
Each imports only Std. The root project’s 167 deliberate `sorry` markers are confined to
the statements of record. [Solution](Solution.lean) exports the proof
library and imports none of these files. The library has no proof holes.
At the repository root, `lake build` includes all fifty-two statement files and prints the 167
expected warnings.

| Subject | Statement file | Comparator path | Count |
| --- | --- | --- | ---: |
| Strict and complete Θ₄ models | [StrictThetaChallenge](StrictThetaChallenge.lean) | [comparator.json](comparator.json) | 2 |
| Complete Θₙ and n-fold models | [ThetaGridChallenge](ThetaGridChallenge.lean) | [comparator/theta_grid.json](comparator/theta_grid.json) | 3 |
| Strict and complete four-fold models | [PresentationChallenge](PresentationChallenge.lean) | [comparator/presentation.json](comparator/presentation.json) | 2 |
| Tamsamani and complete n-fold models | [FoldedChallenge](FoldedChallenge.lean) | [comparator/folded.json](comparator/folded.json) | 3 |
| Strict and Tamsamani models in dimension four | [CorollaryChallenge](CorollaryChallenge.lean) | [comparator/corollary.json](comparator/corollary.json) | 2 |
| Orders, padding, components and units | [Challenge](Challenge.lean) | [comparator/core.json](comparator/core.json) | 10 |
| Globular resolutions, units and pullbacks | [CellsChallenge](CellsChallenge.lean) | [comparator/cells.json](comparator/cells.json) | 4 |
| Collapses | [CollapseChallenge](CollapseChallenge.lean) | [comparator/collapse.json](comparator/collapse.json) | 3 |
| Strict Segal descent to components | [ComponentChallenge](ComponentChallenge.lean) | [comparator/component.json](comparator/component.json) | 1 |
| Active maps and refinement orders | [CutsChallenge](CutsChallenge.lean) | [comparator/cuts.json](comparator/cuts.json) | 3 |
| Ordered partitions and active ordinal maps | [PartitionChallenge](PartitionChallenge.lean) | [comparator/partitions.json](comparator/partitions.json) | 2 |
| Functorial attachment and diagonal lifting | [FillingChallenge](FillingChallenge.lean) | [comparator/filling.json](comparator/filling.json) | 3 |
| Kan fibrations and simplicial homotopy | [KanChallenge](KanChallenge.lean) | [comparator/kan.json](comparator/kan.json) | 5 |
| Homotopy ends and reflective restriction | [EndsChallenge](EndsChallenge.lean) | [comparator/ends.json](comparator/ends.json) | 4 |
| Natural lifts with prescribed boundary and varying base | [NaturalChallenge](NaturalChallenge.lean) | [comparator/natural.json](comparator/natural.json) | 3 |
| Based nullhomotopy and the inclusion of the loop fibre | [LoopsChallenge](LoopsChallenge.lean) | [comparator/loops.json](comparator/loops.json) | 1 |
| The punctured diagram and the join | [JoinChallenge](JoinChallenge.lean) | [comparator/join.json](comparator/join.json) | 1 |
| Products and unique changes of occurrence names | [ProductsChallenge](ProductsChallenge.lean) | [comparator/products.json](comparator/products.json) | 2 |
| Antichains on the enlarged alphabet | [AntichainsChallenge](AntichainsChallenge.lean) | [comparator/antichains.json](comparator/antichains.json) | 5 |
| Binary coarsenings and connected nerves | [RootsChallenge](RootsChallenge.lean) | [comparator/roots.json](comparator/roots.json) | 3 |
| Wire components and horizontal seams | [SeamsChallenge](SeamsChallenge.lean) | [comparator/seams.json](comparator/seams.json) | 4 |
| Refinement of labelled interval tables | [TablesChallenge](TablesChallenge.lean) | [comparator/tables.json](comparator/tables.json) | 4 |
| The loop in the free two-cell | [SquareChallenge](SquareChallenge.lean) | [comparator/square.json](comparator/square.json) | 4 |
| The binary Segal inclusion | [BinaryChallenge](BinaryChallenge.lean) | [comparator/binary.json](comparator/binary.json) | 4 |
| Localization of diagram inverses | [SegalChallenge](SegalChallenge.lean) | [comparator/segal.json](comparator/segal.json) | 2 |
| Rectangular density and left Kan extension | [DensityChallenge](DensityChallenge.lean) | [comparator/density.json](comparator/density.json) | 3 |
| Occurrence naming and unary padding | [PaddingChallenge](PaddingChallenge.lean) | [comparator/padding.json](comparator/padding.json) | 3 |
| Simultaneous substitution | [FlagChallenge](FlagChallenge.lean) | [comparator/flag.json](comparator/flag.json) | 2 |
| Mapping classes and roofs | [MappingChallenge](MappingChallenge.lean) | [comparator/mapping.json](comparator/mapping.json) | 2 |
| Fixed boundaries and naturality | [FixedChallenge](FixedChallenge.lean) | [comparator/fixed.json](comparator/fixed.json) | 2 |
| Recognition in all finite dimensions | [RecognitionChallenge](RecognitionChallenge.lean) | [comparator/recognition.json](comparator/recognition.json) | 7 |
| Localization and translations | [LocalizationChallenge](LocalizationChallenge.lean) | [comparator/localization.json](comparator/localization.json) | 3 |
| Inverses and strict refinements on relative diagrams | [DiagramChallenge](DiagramChallenge.lean) | [comparator/diagrams.json](comparator/diagrams.json) | 2 |
| Ordinary localization and the two-dimensional selector | [OrdinaryChallenge](OrdinaryChallenge.lean) | [comparator/ordinary.json](comparator/ordinary.json) | 4 |
| Transport of cell labels over a boundary path | [TransportChallenge](TransportChallenge.lean) | [comparator/transport.json](comparator/transport.json) | 4 |
| Products and strict translations | [ActionsChallenge](ActionsChallenge.lean) | [comparator/actions.json](comparator/actions.json) | 2 |
| The walking point and the unit test | [WalkingPointChallenge](WalkingPointChallenge.lean) | [comparator/walking_point.json](comparator/walking_point.json) | 8 |
| Three-dimensional selector on positive powers | [SelectorChallenge](SelectorChallenge.lean) | [comparator/selector.json](comparator/selector.json) | 1 |
| Computad pasting on Θ₄ | [ComputadChallenge](ComputadChallenge.lean) | [comparator/computad.json](comparator/computad.json) | 5 |
| One-dimensional pasting | [PastingChallenge](PastingChallenge.lean) | [comparator/pasting.json](comparator/pasting.json) | 1 |
| Positive restriction, left Kan extension and markings | [PositiveChallenge](PositiveChallenge.lean) | [comparator/positive.json](comparator/positive.json) | 4 |
| Planar histories and contraction | [WiresChallenge](WiresChallenge.lean) | [comparator/wires.json](comparator/wires.json) | 5 |
| Simultaneous substitution | [ContextsChallenge](ContextsChallenge.lean) | [comparator/contexts.json](comparator/contexts.json) | 3 |
| Cubes, event orders and factorizations | [ReplacementsChallenge](ReplacementsChallenge.lean) | [comparator/replacements.json](comparator/replacements.json) | 6 |
| Relative extension | [RelativeChallenge](RelativeChallenge.lean) | [comparator/relative.json](comparator/relative.json) | 3 |
| Large classifying diagrams and their reflections | [ClassifyingChallenge](ClassifyingChallenge.lean) | [comparator/classifying.json](comparator/classifying.json) | 3 |
| Universal mapping property of the relative nerve | [UniversalChallenge](UniversalChallenge.lean) | [comparator/universal.json](comparator/universal.json) | 2 |
| Homotopy of relative nerves | [RezkChallenge](RezkChallenge.lean) | [comparator/rezk.json](comparator/rezk.json) | 3 |
| Free three-category and planar letters | [StrictChallenge](StrictChallenge.lean) | [comparator/strict.json](comparator/strict.json) | 1 |
| Proper subpastings | [SupportChallenge](SupportChallenge.lean) | [comparator/support.json](comparator/support.json) | 1 |
| Wreath coordinates and globe boundaries | [ThetaChallenge](ThetaChallenge.lean) | [comparator/theta.json](comparator/theta.json) | 3 |
| Multisimplicial spaces | [TamsamaniChallenge](TamsamaniChallenge.lean) | [comparator/tamsamani.json](comparator/tamsamani.json) | 4 |

Each configuration selects its own declarations. A Palomar submission
would select **one** configuration, the repository root and the shared
[metadata](formalization.yaml) at a fixed public commit. The default
configuration selects the joint Θ₄ statement for Theorems 1.1 and 1.2.
Each statement file meets Palomar's hard source limits of 1,000 lines
and 100 KiB. Seventeen files exceed the suggested 300 lines. Twelve of
those also exceed 32 KiB. In particular the default statement includes
the definitions of both relative categories so that it can be read
independently of the proof. The [submission checks](scripts/check-submission.rb)
list the larger files with their exact line and byte counts. Palomar
checks the size of the rendered page separately.

On Linux with bubblewrap, Python 3 and user namespaces, run each comparison
in a fresh checkout without a .lake directory. This loop uses clean archives
of the current commit.

```sh
set -e
for cfg in comparator.json comparator/*.json; do
  work=$(mktemp -d)
  git archive HEAD | tar -x -C "$work"
  "$work/scripts/compare.sh" "$cfg"
done
```

The [script](scripts/compare.sh) enables the bundled NanoDa and con-ron
kernels in a temporary configuration in addition to Lean's kernel.
[CI](.github/workflows/check.yml) checks each configuration and runs the
library audit. Palomar runs its own verification and editorial review.

## Mathematical scope by section

All declaration names below begin with `WeakUnits.`. The table above
links to the exact hypotheses. Additional library theorems mentioned
alongside the compared statements are included in the full audit.

[CoherentMultiplication](WeakUnits/CoherentMultiplication.lean)
realizes the strict product span by a single natural transformation
on the two hom presheaves. Both translations use the same inverse
of the product comparison. [NaturalUnitTest](WeakUnits/NaturalUnitTest.lean)
tests the resulting translations by homotopy inverses in presheaf
mapping spaces. [LocalizedWeakUnits](Geometry/Geometry/LocalizedWeakUnits.lean)
tests idempotence by a path and both translations by equivalence edges
in the localization of complete Θ-spaces. The unit criterion needs no
prior choice of a weak unit.

[MultiplicationChoices](WeakUnits/MultiplicationChoices.lean)
models natural compositions together with a comparison path to the
realized strict map as a mapping-path fibre.
[LocalizedMultiplicationChoices](Geometry/Geometry/LocalizedMultiplicationChoices.lean)
proves its realization contractible. [ChoiceFreeUnitCriterion](Geometry/Geometry/ChoiceFreeUnitCriterion.lean)
identifies the marked cells using all such choices and shows independence
of the binary presentation.

[NaturalAssociativity](WeakUnits/NaturalAssociativity.lean) compares the
two parenthesizations simultaneously at every shape. It checks the strict
law on a common labelled source and cancels the comparison to the triple
product. [LocalizedAssociativity](Geometry/Geometry/LocalizedAssociativity.lean)
gives a path in the realized mapping space and equality in the homotopy
category of the localized complete models.

[NaturalIdentityLaws](WeakUnits/NaturalIdentityLaws.lean) proves
that a cell is a weak unit precisely when both translations are naturally
homotopic to the identity. The converse reads off idempotence at the
candidate itself. [LocalizedIdentityLaws](Geometry/Geometry/LocalizedIdentityLaws.lean)
expresses this criterion by identity arrows for every multiplication with
a comparison path.

[NaturalCompositionSquare](WeakUnits/NaturalCompositionSquare.lean)
proves preservation of multiplication by an inner marked strict map,
with independent binary presentations at source and target.
[TranslationNaturality](WeakUnits/TranslationNaturality.lean) restricts
the square at an arbitrary candidate, and
[LocalizedCompositionSquare](Geometry/Geometry/LocalizedCompositionSquare.lean)
proves commutativity in the localized homotopy category.

[UnitsOnEndomorphisms](WeakUnits/UnitsOnEndomorphisms.lean)
detects units on a single endomorphism object and proves transport
through an equivalence there.
[AutomaticUnitPreservation](WeakUnits/AutomaticUnitPreservation.lean)
deduces preservation of every marking by induction from the recursive
Dwyer–Kan test alone. [AutomaticFourUnits](WeakUnits/AutomaticFourUnits.lean)
and [AutomaticLocalizedEquivalence](Geometry/Geometry/AutomaticLocalizedEquivalence.lean)
specialize this to the explicit four layers and identify the corresponding
equivalence edges of the localization.

[IntrinsicDKTheorem](WeakUnits/IntrinsicDKTheorem.lean) proves
preservation of units, detection on parallel classes and transport of
the selector criterion using strict cell data in the statements.
[CellClassHomeomorphism](Geometry/Geometry/CellClassHomeomorphism.lean)
and [CellwiseClassEquivalence](Geometry/Geometry/CellwiseClassEquivalence.lean)
identify the class bijections with homeomorphisms of the spaces of path
components on labelled boundaries.

[RealizedOrdinaryCategory](WeakUnits/RealizedOrdinaryCategory.lean)
takes components of the realized homs as arrows. Its product comes
from realized multiplication. [RealizedOrdinaryIsomorphisms](WeakUnits/RealizedOrdinaryIsomorphisms.lean)
represents an isomorphism and its inverse by original cells with the
specified endpoints. [RealizedOrdinaryTest](Geometry/Geometry/RealizedOrdinaryTest.lean)
uses Mathlib essential surjectivity and equivalence edges in the hom
localizations. [RealizedOrdinaryArrows](Geometry/Geometry/RealizedOrdinaryArrows.lean)
identifies these ordinary arrows, their products and the action of maps
on path components.

[OrdinaryUnitPreservation](WeakUnits/OrdinaryUnitPreservation.lean)
tests preservation of the outer marking on one unit per object.
[OuterUnitRecognition](Geometry/Geometry/OuterUnitRecognition.lean)
uses invertibility of the induced idempotent in the target category.
[UnitalOrdinaryAction](Geometry/Geometry/UnitalOrdinaryAction.lean)
characterizes preservation by the existence of ordinary functors with
the prescribed maps on objects and arrows and proves uniqueness.

[StrictSourceProducts](WeakUnits/StrictSourceProducts.lean) forms
binary products of recursive globular models with marked strict maps.
[StrictSourceComparison](WeakUnits/StrictSourceComparison.lean)
identifies the pair of realized projections as a pointwise equivalence
and proves stability of DK maps under products. The
[Mathlib limit cones](Geometry/Geometry/StrictSourceProducts.lean)
give finite products in each dimension.

[TransportLocalizedLimits](WeakUnits/TransportLocalizedLimits.lean)
compares the tests for small products and sums under equivalences of
localizations. [PresentedConeTests](WeakUnits/PresentedConeTests.lean)
allows the comparison functor to identify distinct arrows.
[StrictProductMapping](WeakUnits/StrictProductMapping.lean) computes the
map induced by the two projections in each dimension.
[StrictProductArrows](Geometry/Geometry/StrictProductArrows.lean)
proves the binary product property on localized mapping spaces in
dimension four.

[DisjointLayer](WeakUnits/DisjointLayer.lean) constructs a tagged
family of cells over a common boundary signature and proves both
strict product laws. [DisjointBoundaries](WeakUnits/DisjointBoundaries.lean)
shows that composable boundaries retain one tag at every next layer.
[DisjointUniversal](WeakUnits/DisjointUniversal.lean) and
[NonunitalCoproducts](Geometry/Geometry/NonunitalCoproducts.lean)
construct small coproducts of strict nonunital globular categories,
including the empty family.

[ConnectedStrings](WeakUnits/ConnectedStrings.lean) proves that a
positive diagram has a single tag, determined by its first vertex.
[PositiveNerveSums](WeakUnits/PositiveNerveSums.lean) splits the nerve
naturally along the summands. [NerveOfDisjointUnion](Geometry/Geometry/NerveOfDisjointUnion.lean)
proves that the positive nerve functor preserves these coproducts.

[PartitionFibres](WeakUnits/PartitionFibres.lean) identifies the
summands of a partition of simplicial sets with the fibres of the
index map and transfers zero truncation.
[PartitionHomFibres](WeakUnits/PartitionHomFibres.lean) recovers the
hom diagram of a summand.
[PartitionRealization](Geometry/Geometry/PartitionRealization.lean)
identifies the geometric realization with the topological disjoint
union by a homeomorphism carrying every inclusion to the realized map.

[PartitionCoverage](WeakUnits/PartitionCoverage.lean) propagates the
coverage and truncation tests down every labelled summand.
[SumLabelling](WeakUnits/SumLabelling.lean) applies the result to
the actual disjoint union of strict globular models.
[CanonicalSumEquivalence](WeakUnits/CanonicalSumEquivalence.lean)
proves that the map induced by the realized inclusions is a pointwise
equivalence. [RealizedStrictSums](Geometry/Geometry/RealizedStrictSums.lean)
identifies its topological realization on each summand.

[StrictSumDescent](WeakUnits/StrictSumDescent.lean) proves that a
family of marked strict maps has a marked copairing.
[StrictSourceSums](Geometry/Geometry/StrictSourceSums.lean)
exhibits the resulting small coproducts and their stability under DK
equivalences. [StrictSumArrows](Geometry/Geometry/StrictSumArrows.lean)
proves their universal property in the localized arrow fibres in
dimension four, with the actual restrictions to all summands.

**Strict functors from the positive nerve (§7).** At each boundary, naturality on points and suspensions recovers the object function and the hom transformation. Column inclusions recover every entry of a string. The outside face of the two-column string forces compatibility with the new product, and multiplication of two suspensions forces all lower products. Induction gives mutually inverse maps between strict functors and positive transformations. The marked inverse restricts to maps preserving weak units, giving fully faithful functors into simplicial presheaves and into marked diagrams, respectively. This is a statement about ordinary categories before localization.

**Hom objects with their own dimension (§7).** Reindex a finite interval of directions by its starting dimension and restrict to a fixed boundary. The resulting tower has the original cells in that fibre. The string comparison is invertible and natural, commutes with every retained product, and identifies all unit markings in both directions by the recursive coverage test. Thus a hom taken inside a larger tower is represented by a model of the required smaller dimension. Its realization is isomorphic to the original hom realization, with a homeomorphism on each topological section.

**Recursive composition (Definition 7.1).** The hom objects of a model of dimension n+1 now lie in the dimension-n relative category itself. Their composition is a strict arrow out of its binary product. On generalized elements it is computed by the corresponding globular product on every positive shape. The associative diagram commutes on every generalized triple. Every strict source arrow acts by composition-preserving hom functors. The [recursive criterion](Geometry/Geometry/RecursiveHomEquivalences.lean) tests a weak equivalence by essential surjectivity and weak equivalences between the standalone hom objects.

**Marked diagrams of finite products (§7.4).** `ModelFor` records a strict model and a two-sided isomorphism of its marked nerve with a specified diagram. Its arrow lifting respects identity and composition, and the isomorphism persists under realization. Finite products are constructed recursively, starting at the terminal model. Their projections have the categorical product property and correspond to evaluation at the factors.

**Markings of disjoint unions (§7).** A fixed-boundary motion in a disjoint union with endpoints in a summand lies in the same summand. Together with the comparison of the two boundary faces, this proves that each inclusion reflects as well as preserves the weak-unit marks. The coproduct in the source therefore represents the tagged sum of marked nerves, with its specified inclusions.

**The actual outer levels of Proposition 7.4.** Each outer degree is a coproduct indexed by object strings of products of lower hom models. The maps for injections of ordinals are strict functors. The marked positive nerve of this semisimplicial diagram identifies naturally with the marked horizontal rows. The [rectangular formula](WeakUnits/RowModelHorizontal.lean) includes simultaneous restrictions on both indices. [OuterStrictRowsTheorem](Geometry/Geometry/OuterStrictRowsTheorem.lean) identifies its realized diagram with the normalized Segal diagram after any functor inverting pointwise equivalences, including degree zero.

[RowsAsLabels](Geometry/Geometry/RowsAsLabels.lean) proves the equality
of the two labels for every outer restriction by evaluating at the
underlying string. It packages the normalized table as an objectwise
universal labelling of the semisimplicial family of marked sums.

[PrecomposeLabels](Geometry/Geometry/PrecomposeLabels.lean) proves
strict functoriality of the completed comparison in its marked source.
Changing that source by a natural isomorphism preserves universality.

[StrictRowLabels](Geometry/Geometry/StrictRowLabels.lean) transports
these labels to the marked nerves of the strict levels. The resulting
common target has strictly equal labels on the two legs before
localization. Each normalized level is complete and top-truncated.
Its face operator is pointwise weak exactly when the original strict
face is a DK equivalence.

**Naturality in the original model (§7).** A strict functor acts on all the row models at once. Restriction to a horizontal slice retains the markings shifted down by one dimension. This action commutes with all face maps. The resulting functor into semisimplicial objects has the same faces as the coproduct-of-products description. Its comparison with horizontal restriction is natural in the original strict functor as well as in the outer index.

**Segal limit before localization.** At each positive shape the vertices and adjacent columns, with their two incidences, determine one string. The filler is natural in the shape and in simplicial parameters. Consecutive edges detect the row marking. Full faithfulness of the marked nerve therefore lifts the unique filler to an actual strict source arrow. The resulting [multifork](Geometry/Geometry/StrictRowLimit.lean) is limiting in the dimension-n source for every row length, including zero.

**The hom object as a fibre.** The one-column inclusion preserves and reflects each inner mark. For every strict test model the fixed-endpoint condition recovers a unique map to the recursive hom model, naturally by uniqueness. In [the pullback square](Geometry/Geometry/StrictRowFibre.lean) the endpoint map goes to the actual binary product of the zeroth row with itself. Its fibre over the pair of objects is the hom of the enriched source, with the same strict arrows.

**The multiplication from the strict Segal limit.** The two edges of a composable pair determine a length-two row. Evaluating the filler at every shape identifies it with the binary pasting string. Its diagonal computes the original composition. The [categorical equality](Geometry/Geometry/StrictSegalMultiplication.lean) compares the actual limit lift with multiplication on the pullback hom objects for every test object.

**Multiplication after realization.** The comparison from the realized strict product to the product of the original realized hom objects is a pointwise equivalence. With this comparison and the hom isomorphism, every coherent choice of multiplication gives a [path of natural maps](Geometry/Geometry/LocalizedFibreMultiplication.lean) to the strict composite. Conversely, agreement after precomposing with that comparison [detects the component](Geometry/Geometry/LocalizedProductRecognition.lean) of multiplication. The square commutes in the localized homotopy category.

**The discrete object set.** At level zero the actual maps naming each vertex exhibit a [coproduct of terminal objects](Geometry/Geometry/StrictDiscreteRow.lean). The extension is defined on marked nerves at all shapes, including the empty family of vertices.

**Functorial hom fibres.** For every strict arrow, the object map is recovered on named vertices and the lower functor on any pair of objects is the restriction of the first-row action. Its [universal characterization](Geometry/Geometry/StrictRowFunctoriality.lean) is tested on arbitrary strict families of arrows.

**Recovering strict functors from their enriched data.** A function on objects, unit-preserving hom maps, the composition law on generalized elements and preservation of outer weak units suffice. Every pair of labels at a positive shape can be tested on one product. This yields a map of the inner systems, from which the strict tower map is reconstructed. The two constructions give a [bijection](Geometry/Geometry/GlobularFunctorEquivalence.lean) on arrows with the prescribed object and hom actions.

**Assembly with additional directions.** Start with a family of given towers, one selected boundary in each, and strictly commuting products of the resulting nerves, natural on the positive site. The assembly theorem realizes this system by a single tower. Vertices give the next layer and one-column diagrams give the lower operations. The long binary face forces mixed interchange. The [coverage proof](WeakUnits/PackingCoverage.lean) transfers the top-degree bijection and all lower surjectivity tests, so admissibility and both directions of marking preservation follow. The individual hom models are [strictly isomorphic](Geometry/Geometry/IndexedTowerAssembly.lean) to the prescribed ones.

**Recovering the given composition.** For a set of objects and an associative family of strict composition arrows, [Enrichment](WeakUnits/EnrichmentAssembly.lean) constructs the inner tower on pairs of objects. Composition preserves every inner marking. The fibre isomorphisms identify its composition on all parameter objects with the prescribed maps. For an admissible outer layer this gives a [commutative square](Geometry/Geometry/AssembledHomMultiplication.lean) in the strict source category.

**The weak-unit condition for reconstruction.** The [input test](WeakUnits/EnrichmentWeakUnit.lean) uses the realized strict product projections and the given composition arrow. The map to the triangle space is a pointwise equivalence, and intertwines both input edges and the output edge exactly. This gives the [two-way criterion](WeakUnits/EnrichmentRecognition.lean) on each endomorphism and on the entire tower. [Reconstruction](Geometry/Geometry/AdmissibleEnrichment.lean) needs only existence of weak units at each object, with no chosen identities.

**Unit detection under extraction.** For every recursive layer the [product of its extracted hom models](WeakUnits/ExtractedTriangle.lean) compares to its triangle diagram by an equivalence with exact projection equations. [Each vertex](WeakUnits/ExtractedWeakUnits.lean) is a weak unit precisely when its image under this comparison is marked as one. Two arrows whose composites are weak units in the enrichment [detect isomorphism](WeakUnits/ExtractedIsomorphisms.lean) in the ordinary truncation.

**Strict enrichments as a relative category.** [Objects and arrows](WeakUnits/EnrichmentCategory.lean) are given solely by the input hom models, associative strict composition and the weak-unit test for their realized translations. A strict enriched functor preserves these units. [Extraction](WeakUnits/EnrichedRelativeFunctor.lean) respects composition and identities, gives a bijection on every hom set and [reflects and preserves](Geometry/Geometry/EnrichedEmbedding.lean) Dwyer–Kan equivalences, including essential surjectivity in the ordinary truncation.

**Categorical equivalence.** The canonical hom isomorphisms make a pair of strict enriched functors, inverse on the nose. Their [assembly isomorphism](WeakUnits/ReassembledIsomorphism.lean) proves essential surjectivity. The resulting [equivalence of categories](Geometry/Geometry/EnrichedCategoryEquivalence.lean) is defined in every positive dimension.

**Localization in every positive dimension.** The [relative assembly functor](WeakUnits/EnrichedAssemblyFunctor.lean) reflects weak equivalences. Both composites have natural comparison isomorphisms. These yield [two-sided localized inverses](WeakUnits/EnrichedLocalization.lean) also for relative diagrams of any small shape. [EnrichedLocalizations](Geometry/Geometry/EnrichedLocalizations.lean) compares the quasicategorical localization functors, the spaces of inverting functors and the ordinary Mathlib localizations.

**Theorems 1.1 and 1.2 from the recursive definition.** [Representation](Geometry/Geometry/EnrichedModelRepresentation.lean) starts from a fibrant object of the truncated Θ₄ model category. It returns a strict enrichment in three-dimensional hom models with weak units, and two weak equivalences inverse up to homotopy. [Realization](Geometry/Geometry/EnrichedModelRealization.lean) assembles the enrichment and applies the marked cylinder construction. It detects DK equivalences and induces the two-sided comparison with the localization of the whole presheaf model category.

**Two recursive endpoints (Corollary 15.2).** The [comparison with Tamsamani objects](Geometry/Geometry/EnrichedTamsamaniEquivalence.lean) begins with the category of strict enrichments in three-dimensional models and ends in the recursively defined category of Tamsamani four-categories. Both functors detect weak equivalences. The same pair induces the quasicategorical and ordinary equivalences.

**Selector criterion before assembly (Proposition 14.2).** The [strict selector composites](WeakUnits/EnrichedTranslationDK.lean) use the products of the given hom models and the actual multiplication arrows. Each tests its own translation. The [existential and universal statements](Geometry/Geometry/EnrichedSelectorTest.lean) require only the inner assumptions in dimensions up to four. The criterion can also be tested on the [images of the arrows](Geometry/Geometry/LocalizedEnrichedSelector.lean) in any quasicategorical localization of the inner category.

**Named homs before completion (Proposition 7.4).** For [assembly on enriched functors](WeakUnits/AssembledArrowComponents.lean) the restriction to a hom nerve is exactly the given hom arrow in the original coordinates. The [named objects](WeakUnits/AssembledLabels.lean) meet every component. For each pair, the realized input hom maps by a pointwise equivalence to the fibre between the two names. The comparison is [natural up to homotopy](WeakUnits/AssembledNaturality.lean) at every test object, and the induced map on that fibre is a pointwise equivalence precisely when the input hom arrow is DK.

**Cylinder realization of an enrichment (Proposition 7.4).** The [strict functor](Geometry/Geometry/CompletedEnrichedFunctor.lean) applies the positive nerve with all the recursive markings, then completes the mapping-cylinder pushout. For the [hom formula](Geometry/Geometry/CompletedEnrichedHoms.lean) both sides now use these actual completions. The source is the completion of the input hom and the target is the mapping object between the named vertices of the outer completion. The comparison is a pointwise equivalence. Its [naturality square](Geometry/Geometry/CompletedEnrichedNaturality.lean) commutes up to simplicial homotopy at each test object. The [joint theorem](Geometry/Geometry/CompletedEnrichedTheorem.lean) includes the marked mapping comparisons on the positive, pure and rectangular sites, coverage of objects, the component calculation on named boundaries and detection of DK equivalences.

**Quasi-units on the given homs (Definition 7.1).** Choose a natural homotopy inverse of the comparison of the strict binary product with the product of realizations. This gives a single [multiplication](WeakUnits/EnrichedRealComposition.lean). Agreement with the realized strict multiplication determines its homotopy class. [Independence and associativity](WeakUnits/EnrichedProductChoice.lean) hold by homotopies natural in all shapes. An arbitrary loop is a [weak unit exactly when](WeakUnits/EnrichedQuasiUnits.lean) both translations admit such a homotopy to the identity for every other object. This includes the reverse implication without a separate idempotence assumption.

**Ordinary truncation on input homs (Definition 7.1).** The [arrows](WeakUnits/EnrichedClassOperations.lean) are the components of the object spaces of the realized input homs. Every arrow has a strict representative. Composition descends to the specified multiplication of vertices, and [precisely the weak units](WeakUnits/EnrichedOrdinaryCategory.lean) represent identities. The induced ordinary functor is [essentially surjective](Geometry/Geometry/CompletedEnrichedTruncation.lean) and all the completed hom maps are equivalences precisely for a DK equivalence. In that case the ordinary functor is itself an equivalence.

**Outer marking (Proposition 7.4).** Retain only an object function and strict inner functors respecting products of composable arrows. These data already give a [natural homotopy](WeakUnits/EnrichedMultiplicationNaturality.lean) for multiplication. At each object, the image of any weak unit in the ordinary truncation is [one idempotent](WeakUnits/EnrichedIdempotentImage.lean). Its [invertibility](Geometry/Geometry/EnrichedMarkingCriterion.lean) at every object is equivalent to preservation of all outer units. In fact, it suffices that the image of each map on endomorphism classes contains the target identity. The [DK tests](Geometry/Geometry/EnrichedDKLifts.lean) therefore characterize exactly the multiplicative data lifting uniquely to a functor that induces an equivalence of completed realizations.

**Relative homotopies in the hom formula (Proposition 7.4).** Both routes from the completed input hom to the new mapping object agree on the [entire positive hom nerve](Geometry/Geometry/CompletedEnrichedTracks.lean). This includes the specified labels in every dimension. The [space of homotopies](Geometry/Geometry/CompletedEnrichedHomotopies.lean) with these endpoints and stationary restriction is acyclic and has contractible geometric realization. The homotopies act simultaneously at all shapes and respect all operators.

**Successive realizations (Proposition 7.4).** Both the [outer stage and each original hom](WeakUnits/EnrichedRecursiveStages.lean) may use the recursively produced complete targets. Each hom comparison is determined up to simultaneous homotopy by restriction from the marked realization. After mapping-cylinder replacement, every [lift of the strict map](WeakUnits/EnrichedRecursiveLifts.lean) induces the expected action on homs. Projection to the chosen stages [transports this action](WeakUnits/EnrichedStageTransport.lean). The result is [independent of the lift](WeakUnits/EnrichedStageUniqueness.lean), detects the local DK test and respects [identities and composition](WeakUnits/EnrichedStageLaws.lean) up to presheaf homotopy.

**One representative for both realizations (Theorem 1.1).** The
[representation theorem](Geometry/Geometry/SelectedRecursiveTheorem.lean)
uses the prescribed frames, four-cell operations and weak units of one
selected model. The [input enrichment](WeakUnits/EnrichedSelectedTheorem.lean)
is read from it and reassembled by a strict isomorphism. Its successive
completion realizes each enriched hom recursively. The maps from its
cylinder completion and successive completion to the given presheaf agree
over the original model up to homotopy. The comparison out of successive
completion is unique in the mapping space's set of components under
this condition.

**Fixing the original span.** [SelectedComparisonMap](Geometry/Geometry/SelectedComparisonMap.lean) and [PrescribedSelectedMap](Geometry/Geometry/PrescribedSelectedMap.lean) start with the native
positive label of the chosen representative. After reassembly the
comparison restricts to this label by equality. Its composite with
the inclusion of the original realization is the specified map.
[SelectedStageComparison](Geometry/Geometry/SelectedStageComparison.lean) compares it to the map obtained by successive completion.
[PrescribedRepresentation](Geometry/Geometry/PrescribedRepresentation.lean) proves contractibility of the realized fibre and of the spaces
of homotopies with both endpoints and all labels fixed. [FibrantSelectedModel](Geometry/Geometry/FibrantSelectedModel.lean) places
these maps in the model structure on truncated complete Θ₄-spaces.

[CompleteLabelEdges](Geometry/Geometry/CompleteLabelEdges.lean) identifies the boundary tests with the existence of a coherent
isomorphism extending the corresponding edge in any ambient localization.
[PrescribedImage](Geometry/Geometry/PrescribedImage.lean) and [SelectedEssentialSurjectivity](Geometry/Geometry/SelectedEssentialSurjectivity.lean) use these particular representatives to prove essential
surjectivity *inside* the full subcategory. [SelectedGridObjects](Geometry/Geometry/SelectedGridObjects.lean) carries the same
representatives through the Tamsamani comparison and the grid model.

**Realized translations (Definition 7.1).** Choose the successive
realization of each hom and of each strict product, or any other
presentation with maps representing the prescribed labels. The two
[projections](WeakUnits/SuccessiveProjections.lean) give an equivalence
with the product of the realizations. The resulting
[multiplication](WeakUnits/SuccessiveMultiplication.lean) is associative
up to a natural interval homotopy. The [weak-unit test](WeakUnits/SuccessiveUnitTest.lean)
uses these actual translations. It is equivalent both to simultaneous
identity homotopies and, in the indicated dimensions, to the strict
selector test of Proposition 14.2.

**The ordinary category in Definition 7.1.** The arrows of the
[ordinary truncation](WeakUnits/SuccessiveOrdinaryCategory.lean)
are now the components of the chosen successive realizations.
Composition comes from the realized strict binary functor, and any
weak unit represents the identity. Changing from marked to successive
realization gives a [natural equivalence](Geometry/Geometry/SuccessiveCategoryChange.lean).
The [DK test](Geometry/Geometry/SuccessiveOrdinaryTest.lean) uses
Mathlib essential surjectivity and the actual assigned maps between
the realizations of the homs.

### Representation and weak units (Theorem 1.1 and §§6–8, 14)

[Cells.resolution_exists](WeakUnits/Resolution.lean) starts with a strict
nonunital globular four-category. It constructs a resolution on the same
objects, free in degrees 1–3 for equal-dimensional products subject to
associativity and interchange. The label map is onto over every prescribed
boundary and bijective in degree four. [Cells](WeakUnits/Cells.lean)
constructs the typed terms and quotient. The companion `from_diagrams`
starts with a strict lower skeleton and diagrams for composition in the
top fibres.

[Cells.Resolution.representation_on_classes](WeakUnits/Detection.lean)
starts at equality in degree four. At each lower dimension a comparison
in each direction must have composites acting as identities modulo the
previous relation. The resolution detects all four relations and inherits
identity classes if the target has them. With the additional compatibility
of inner units with lower products,
[Cells.Coherent.all_truncations](WeakUnits/Truncation.lean) constructs
equivalences of ordinary truncation categories at every fixed boundary.
For the representatives constructed from complete targets these relations
are detected by the actual components of complete hom objects, as shown
below. For a general strict input the algebraic test alone does not
supply this identification.

### Fixed boundaries (Lemma 6.1)

[FixedChallenge](FixedChallenge.lean) specifies the tower of sites
by the wreath recursion, including the action of each inclusion on
maps. [The first statement](WeakUnits/UniversalFixedTheorem.lean)
constructs the pullback for every labelling. Its restriction is
isomorphic to the prescribed lower diagram. On the top globe it
is a coproduct of actual fibres indexed by parallel pairs. When
the fibres are 0-truncated and the Segal and fibrancy hypotheses
hold, passage to components gives a strict Segal presheaf. The
summand inclusions induce the prescribed bijections on cells.
[The second statement](WeakUnits/UniversalFixedMaps.lean) proves
existence and uniqueness on both sides of the quotient under
simultaneous changes of the labels and the target.

For any test presheaf `F`, [BoundaryTestMaps](Geometry/Geometry/BoundaryTestMaps.lean)
identifies maps to the fixed-boundary object with the pullback
of maps from `F` to the target and maps from the restriction of
`F` to the prescribed lower diagram. The base is the mapping
space into the restricted target. For injectively fibrant inputs
this is a pullback of Kan complexes along a Kan fibration.

This square is natural in the test object and in both inputs
of the labelling. A simultaneous objectwise weak equivalence
between such fibrant inputs induces a homotopy equivalence on
each test space and a homotopy inverse of presheaves for the
map between pullbacks.

A path between two restricted labellings gives a common labelling
in the cotensor of the target by the interval. The two endpoint
maps are weak equivalences. The induced component isomorphism
commutes with the chosen lower identification at every shape,
before imposing any truncation condition on the target.

[BoundaryStrictIso](Geometry/Geometry/BoundaryStrictIso.lean)
lifts the isomorphism to strict four-categories for a Segal target
with 0-truncated top fibres. Its restriction agrees with the
specified identification of the entire three-skeleton.

[BoundaryPathOperations](Geometry/Geometry/BoundaryPathOperations.lean)
shows that one such strict isomorphism induces bijections on every
fixed-boundary component set simultaneously and preserves all four
directions of composition. This is an existence statement for
labellings in the same component.

[Theta.assigned_boundary and four_cells](WeakUnits/AssignedTheorem.lean)
take a strict Segal set presheaf B on Θ₃ and a labelling into the
restriction of an injectively fibrant Segal space X on Θ₄. For the
component result the fibres of the two globe faces in X must be
0-truncated. Here this means that their canonical maps to discrete
components are trivial fibrations. The proofs work for every positive
dimension. Completeness of X is unnecessary for this step.

* [RightKan](WeakUnits/RightKan.lean) proves the right extension property
  in coordinates given by the lower skeleton of each representable.
  [CoskeletalLabels](WeakUnits/CoskeletalLabels.lean) proves the resulting
  bijection of labellings on every sieve, including maps whose source
  has higher dimension than its support.
* [FixedBoundary](WeakUnits/FixedBoundary.lean) constructs the pullback
  over the right extension. [FixedFibration](WeakUnits/FixedFibration.lean)
  verifies the Kan conditions on all three objects and the fibration
  on the leg from X. [FixedSegal](WeakUnits/FixedSegal.lean) proves
  the lifting property for the core by first extending on the lower
  skeleton and then adjoining the remaining supports.
* [ComponentDescent](WeakUnits/ComponentDescent.lean) is the independently
  compared statement. Lifts at globes agree on their proper faces by
  discreteness. [CoreComponents](WeakUnits/CoreComponents.lean) extends
  the lifts using least supports. Thus the projection to components
  is an objectwise trivial fibration and the component presheaf satisfies
  strict Segal bijections.
* [AssignedPairs](WeakUnits/AssignedPairs.lean) computes the two actual
  face restrictions using the [lower isomorphism](WeakUnits/FixedLower.lean).
  Over every parallel pair there is a bijection from the components of
  the corresponding fibre of X. [FixedNatural](WeakUnits/FixedNatural.lean)
  proves naturality of both arrows of the span and of the lower isomorphism.

[Skeleton.lemma_6_1](Geometry/Geometry/ChosenBoundary.lean) accepts any
Mathlib complete Θ₄-space and a map from the lower nerve to its
restriction. Its [conclusion](Geometry/Geometry/KanBoundaryTheorem.lean)
uses Mathlib's chosen right Kan extensions, the adjunction unit, the
pullback and the functor of components. The result holds in every
positive dimension under the Segal and injective lifting assumptions.

* [CollapseLeftKan](Geometry/Geometry/CollapseLeftKan.lean) proves the
  pointwise left extension formula on arbitrary lower diagrams.
  [SkeletonRightKan](Geometry/Geometry/SkeletonRightKan.lean) proves the
  right extension formula. The [pullback comparison](Geometry/Geometry/LabelComparison.lean)
  is natural for simultaneous changes of the labelling and target.
* To lift through the unit, adjoin the lower sections of the larger
  diagram to the smaller one. The resulting map is
  [monic](WeakUnits/RelativeSkeleton.lean) by the split projections
  and a [weak equivalence](WeakUnits/RelativeSkeletonTest.lean) by
  mapping into injective targets. This proves
  [injective fibrancy](WeakUnits/AssignedFibrancy.lean) of the apex.
  [LabelFibreSquare](Geometry/Geometry/LabelFibreSquare.lean) also
  checks the pullback of Kan complexes and fibrations at each shape.
* [PrescribedLower](Geometry/Geometry/PrescribedLower.lean) identifies
  the entire restriction to Θ₃ with the discrete input. The value on
  the four-globe is a [coproduct](Geometry/Geometry/TopGlobeCoproduct.lean)
  of the two-face subcomplexes, indexed by actual parallel pairs.
  This decomposition holds before truncation. Applying Mathlib's
  `mapπ₀` to a summand inclusion gives the
  [cell bijection](Geometry/Geometry/PrescribedCells.lean).
  It [commutes](Geometry/Geometry/PrescribedCellMaps.lean) with maps of
  both the lower nerve and the target. If the top fibres are 0-types,
  the quotient is an objectwise trivial fibration onto a strict nerve.
* [LiteralBoundary](WeakUnits/LiteralBoundary.lean) chooses the carriers
  of this nerve so that its entire restriction equals the given lower
  nerve as a presheaf. Its value on the top globe is the dependent sum
  of the component sets over parallel pairs. Both faces recover the
  original sides. [LiteralFunctor](WeakUnits/LiteralFunctor.lean)
  proves the identity and composition laws for changes of labelling.
  [ExactBoundaryTheorem](Geometry/Geometry/ExactBoundaryTheorem.lean)
  makes the same choice with Mathlib's `π₀` and the chosen pullback.
  The projection sends a vertex in each summand to its own component.
  [ExactGlobeFaces](Geometry/Geometry/ExactGlobeFaces.lean) computes the
  induced map there by `mapπ₀`, and [ExactGlobeSquare](Geometry/Geometry/ExactGlobeSquare.lean)
  checks naturality of both legs on every shape.

The [strictness proof for representables](WeakUnits/StrictRepresentable.lean)
works in all dimensions. It reconstructs the outer string from the
vertex and edge data and fills each crossed slot by induction. It
also proves that the restriction of every representable is a strict
lower nerve. [Skeleton.atShape](Geometry/Geometry/SkeletonMappingFormula.lean)
computes any right extension by the simplicial complex of maps from
that restriction. The formula respects changes of shape and target
and identifies the unit with restriction of families. For a discrete
strict lower input the [extension](Geometry/Geometry/StrictSkeletonFormula.lean)
is strict with [one top cell per parallel pair](WeakUnits/CodiscreteNerve.lean).

There is a converse to the truncation step. Use just the lower
skeleton of the top globe. Its [labellings](Geometry/Geometry/FreeBoundaryLabels.lean)
range bijectively over parallel pairs of vertices. If the value of
every such pullback on the top globe is a 0-type, any prescribed
fibre is a summand of one of those 0-types. This criterion works
even before imposing the Segal conditions. On complete Θ₄-spaces
it [characterizes](Geometry/Geometry/GeometricPairTest.lean) both
strict realizations and their full localized images.

For the [restricted core](WeakUnits/FreeRestrictedCore.lean), a strict
lower nerve admits a unique extension of compatible generator labels.
For any lower Segal fibrant object the restriction on mapping complexes
is a trivial fibration. The proof [transfers proper-part tests](WeakUnits/LowerProperParts.lean)
from the lower site to the filtration and [descends the labels](WeakUnits/RestrictedCoreLabels.lean)
using the split projections. [Right extension](Geometry/Geometry/LowerKanSegal.lean)
therefore preserves Segal fibrant objects. Its [mapping complexes](Geometry/Geometry/EnrichedRestriction.lean)
are unchanged. Both restriction and the [left extension by collapse](Geometry/Geometry/EnrichedCollapse.lean)
preserve Segal equivalences.

The restricted top globe is a [pushout of its two faces](Geometry/Geometry/ParallelFacePushout.lean),
including after geometric realization at each shape. The corresponding
[Kan pullback](Geometry/Geometry/CompatibleGlobeFaces.lean) computes
compatible pairs by the actual face maps. The two-face subcomplex is
[the inverse image of the associated vertex](Geometry/Geometry/GlobeUnitFibre.lean)
under the unit of restriction and right extension. At any shape, a
vertex of the matching space is induced by the [identity labelling](Geometry/Geometry/UniversalSkeletonPoint.lean)
of its strict skeleton. Pulling back along this labelling proves that
[all unit fibres are 0-types](Geometry/Geometry/UnitFibreDetection.lean)
if and only if the top-globe fibres are. This gives an alternative
[image criterion](Geometry/Geometry/UnitPresentation.lean) for the
two full presentations.

[Geometry.lemma_6_1](Geometry/Geometry/FixedBoundary.lean) realizes the
two legs as natural transformations of Mathlib topological presheaves.
The identification of the discrete target commutes with every operator
of the site by [DiscretePresheaves](Geometry/Geometry/DiscretePresheaves.lean).
[BoundaryCells](Geometry/Geometry/BoundaryCells.lean) identifies the
four-cells over each parallel pair with the path components of the closed
subspace cut out by the two topological face equations. The quotient
onto this discrete set has a continuous section and a deformation
stationary on it. Each path component is contractible. All positive
homotopy groups vanish at every point, as proved in
[BoundarySpaces](Geometry/Geometry/BoundarySpaces.lean).

The key comparison [SupportPullbacks](Geometry/Geometry/SupportPullbacks.lean)
commutes realization with inverse images of simplicial subsets and
arbitrary intersections. On each simplex the positive barycentric
coordinates select a face. Membership can be checked there, including
for degenerate representatives. [SubspaceDetection](Geometry/Geometry/SubspaceDetection.lean)
proves independence of representatives, and
[ClosedEmbeddings](Geometry/Geometry/ClosedEmbeddings.lean) uses a finite
union of closed pieces in each simplex to prove closedness of the
realized inclusion.

### Unital categories by iterated enrichment (§§1–2)

`StrictTower.strict` starts at sets. At each successor it takes categories
enriched in the previous cartesian category, with strict enriched functors
as morphisms. Hom objects, identities and composition use just the chosen
terminal object and binary products. The laws are equalities of maps
tested on generalized elements of all domains. `CartesianTower` verifies
the two product universal properties in Mathlib at every level.

For a fully faithful description with strict Segal image, realize
each representable as a shape. Evaluating a map out of the shape
on its generic section gives a bijection with the displayed sections.
`RepresentingShapes` proves the two inverse laws and naturality in both
variables. `ModelTestNerve` constructs the resulting restricted Yoneda
equivalence with the full strict Segal subcategory in Mathlib, and
`StrictShapeInclusion` identifies its restriction along the shape functor
with the Yoneda embedding. The starting description is the one for sets.

One induction step sends an enriched category to its column nerve.
Connectedness of each core keeps the two endpoint labels fixed, so
strictness of the separate hom nerves implies strictness of the whole
arrow object. `FullColumnNerve` recovers a unique enriched functor from
each natural transformation: first read the two endpoint labels, then
use the lower-dimensional density theorem on each hom object. The
unit and composition identities follow by testing on all smaller shapes.
`ColumnEvaluation` gives the fully faithful Mathlib functor and identifies
its values with vertices and a strict map for every successive slot.

The reverse construction takes the strict presheaf of arrows with each
fixed pair of endpoints. The lower-dimensional equivalence realizes it
as a hom object. Density descends the units and composition and proves
their laws, and `ReassembleColumns` identifies every panel. Consequently
`WeakUnits.StrictTower.recognition`
characterizes strict nerves in every finite dimension.
`EnrichedNerveEquivalence` supplies the Mathlib equivalence, realizes
the Yoneda embedding and identifies a map from any string of shapes
with its vertices and strict maps into the consecutive hom objects.

For generators one level below the ambient site,
`SkeletonCoreflection` factors maps uniquely through the lower nerve.
The factorization is bijective at every included shape.
`StrictAdjoining` proves that free extension among all strict functors
is equivalent to the test among all strict Segal presheaves on the
larger site. By `AdjoiningClosure` a free extension using lower shapes
is itself a lower nerve. In Mathlib, `AdjoiningColimit` identifies the
same condition with the colimit of the diagram containing the old
skeleton, a globe for each generator and one relation per face.

Theorem 1.3 is also given directly for towers of strict three-categories.
`StrictThreeShapes` uses the raised three-dimensional nerve on Θ₄.
`FreeVertices` and `StrictThreeAdjoinings` provide the universal
vertex assignment and existence at each step. Nonempty paths and
full sides are tested by strict maps; the middle-column test agrees
with the planar support test. For any choices of the free skeletons
`StrictTower.Computad.Tower.partitionTower` supplies the entire input to
the partition construction. `Geometry.Unital.ThreePasting.theorem_1_3`
gives the three colimits, unique boundary assignments and the comparison
for every choice of boundary pushout, including monicity and the Segal test.

The identification of globes is independent of the free skeleton.
`InternalGlobeCells` defines a positive-dimensional cell to be two
objects and a cell of their hom category. `SuspendedEvaluation`
shows that a strict functor out of the globe is uniquely determined
by the image of its universal cell, and every cell occurs this way.
`GlobeSideEvaluation` identifies source and target by precomposition;
`StrictThreeFaces` checks all six face maps used in the tower.
`CorepresentedCells` makes these identifications natural in Mathlib.

The generating cells can be given as internal cells of the enriched
categories before any nerve is taken. `InternalThreeAttachments`
proves the equivalence of this formulation with the globe-map condition
for all three attachments. A free set of vertices also determines the
discrete nerve, by `InternalVertices`. In arbitrary dimension
`InternalAttachmentCriterion` gives the equivalence between the universal
assignment of cells to strict functors and the multispan colimit.

The three-column computation can be performed in the strict category.
Pair the two cells recursively in the cartesian product and apply the
enriched composition map. This horizontal product is associative and
natural under strict functors. `StrictHorizontalProduct` identifies
restriction along the two maps of the actual four-dimensional test with
the product of three such cells and its middle factor. The natural
bijection for the whole panel is `Geometry.Unital.Disks.rowIso`.

The input to `ThreePasting.theorem_1_3_cells` can be specified before
constructing the third skeleton. `Internal.Plane` uses the universal
properties on objects, arrows and two-cells. Its `empty` lemma tests
for the empty word, and `history` identifies the horizontal test on a
two-cell with the presence of a box and the absence of an input wire
bypassing all boxes in any chosen representative history.
`InternalComputadExistence` proves existence at every stage. For every
choice of the free three-skeleton, the comparison is tested on the
specified generating cells at each of the three stages.

[EnrichedBoundaryTheorem](Geometry/Geometry/EnrichedBoundaryTheorem.lean)
takes the lower category to be an actual strict three-category.
It constructs a strict four-category by four iterations of cartesian
enrichment. Its lower nerve is naturally isomorphic to the given
one. For each pair of parallel internal three-cells,
[EnrichedBoundaryFibres](Geometry/Geometry/EnrichedBoundaryFibres.lean)
identifies the four-cells having those two faces with the Mathlib
path components of the prescribed fibre. The comparison on vertices
is the quotient map. [EnrichedBoundaryMaps](Geometry/Geometry/EnrichedBoundaryMaps.lean)
gives the strict functor induced by a change of labelling, the two
natural squares and the formula on the components.
[FunctorialBoundaryTheorem](Geometry/Geometry/FunctorialBoundaryTheorem.lean)
assembles them on the full comma subcategory of labels with a Segal
target and 0-truncated top fibres. The functor takes values in strict
four-categories. The [lower isomorphisms](Geometry/Geometry/LabelledLowerSpan.lean)
identify the restrictions of the two legs with the comparison of
three-skeleta and the original labelling.
For a [moving parallel pair](Geometry/Geometry/ParallelInputPairs.lean)
the actual globe fibre varies functorially. Its components identify
naturally with the four-cells between the specified endpoints.
This is also a homeomorphism for the quotient topology on the path
components of each geometric realization.

[GlobularProducts](WeakUnits/GlobularProducts.lean) proves the strict
laws in all dimensions of an iterated cartesian enrichment.
[GlobularDirections](WeakUnits/GlobularDirections.lean) gives the exact
domain of each operation. [FixedBoundaryProducts](WeakUnits/FixedBoundaryProducts.lean)
fixes the two input pairs and the output pair before multiplying.
[ComponentProducts](Geometry/Geometry/ComponentProducts.lean) gives
associativity and all six interchanges as equalities in the specified
output component set. [ComponentProductMaps](Geometry/Geometry/ComponentProductMaps.lean)
shows that the maps on components induced by the maps of fibres
preserve these operations.

[StrictProductNerve](WeakUnits/StrictProductNerve.lean) shows that
binary diagrams in a strict nerve detect and reflect products in every
direction. [IntrinsicBoundaryMatching](WeakUnits/IntrinsicBoundaryMatching.lean)
decides which two pairs may be composed from the three-category alone.
For these pairs, [IntrinsicComponentOperations](Geometry/Geometry/IntrinsicComponentOperations.lean)
specifies the product by a vertex of the pullback at the binary shape.
It proves uniqueness of the output pair and of the output component,
compatibility with strictification and naturality under changes of
the labelling and target.

[StrictSelectionTheorem](Geometry/Geometry/StrictSelectionTheorem.lean)
uses the specific representative obtained from the generators of §8.
The selected layers inject into the iterated strict four-category,
including when the boundary varies. Each matching pair admits the
ambient product and [SelectionClosed](WeakUnits/SelectionClosed.lean)
proves the converse and identifies the cell. In degree four
[SelectionInStrictFour](WeakUnits/SelectionInStrictFour.lean)
takes every cell with selected boundary.
[SelectedComponentProducts](Geometry/Geometry/SelectedComponentProducts.lean)
identifies each selected multiplication with the binary diagram on
components of the fixed-boundary pullback. These are the same layers
that enter recursive realization and the equivalence of Theorem 1.1.

### Strict nerve and construction from the target (§§6, 8)

[StrictNerve](WeakUnits/StrictNerve.lean) proves a characterization in
every finite dimension. A strict Segal presheaf on Θₙ is the nerve of a
recursive category object. The object set is constant at each stage.
The equivalence uses the actual wreath site. The
[outer spine](WeakUnits/SpineCriteria.lean) determines composition and
[restriction to suspensions](WeakUnits/HomSegal.lean) gives the inner
Segal condition. [EnrichedFull](WeakUnits/EnrichedFull.lean) recovers a
unique strict functor from each natural map of the resulting nerves.
[BasedIso](WeakUnits/BasedIso.lean) identifies the labelled panels over
a graph with diagrams in the enriched category of legal paths. It retains
the two endpoints even at the empty word. [ComputadSegal](WeakUnits/ComputadSegal.lean)
applies the comparison to the actual free nerves in degrees two and three.

For a Segal fibrant target on Θ₄ the construction
[Rewriting.Construction.generate](WeakUnits/GeneratingTower.lean) starts
from its vertices and takes every one-cell. At each of the next stages,
each filling of a selected parallel pair supplies one generator.
[StepLabelling](WeakUnits/StepLabelling.lean) proves that agreement with
the two attaching sides is necessary and sufficient for extension.
[BuiltDiagrams](WeakUnits/BuiltDiagrams.lean) proves that every planar
term in the equal-dimensional operations is full, in every history
representing it. Thus [LabelledCubes](WeakUnits/LabelledCubes.lean)
allows even a generator parallel to a composite. The resulting labelling
and the component construction give the ambient strict four-category
when the top fibres are 0-truncated.

### Nonunital globular structure from a Segal target (Theorem 1.1, first part)

[Representative.strict_representative](WeakUnits/GlobeCoverage.lean)
constructs a `Cells.Four` and labels on the globes from a Segal fibrant
Θ₄-space with 0-truncated top fibres. It needs no previously chosen
strict skeleton, label, or lift of a boundary.

* [NerveFamilies](WeakUnits/NerveFamilies.lean) keeps the inner strict
  nerve over every fixed boundary. [FamilyLaws](WeakUnits/FamilyLaws.lean)
  derives the next operation and all strict laws. In particular, a natural
  binary operation preserves the product determined by a two-column
  diagram, giving [interchange](WeakUnits/NaturalProducts.lean).
* [SelectedPaths](WeakUnits/SelectedPaths.lean) uses nonempty words.
  [SelectedPlanes](WeakUnits/SelectedPlanes.lean) uses diagrams generated
  without identity whiskers. [Horizontal](WeakUnits/HorizontalDiagram.lean)
  and [vertical](WeakUnits/VerticalValue.lean) binary diagrams identify
  these products with the actual operations on the ambient nerve.
  [SelectedVolumes](WeakUnits/SelectedVolumes.lean) closes the generating
  three-cells under all three products. All four-cells over the selected
  parallel pairs are retained.
* [LowerCoverage](WeakUnits/LowerCoverage.lean) gives a lift of each
  vertex of the target over each prescribed pair through dimension three.
  [TopCoverage](WeakUnits/TopCoverage.lean) gives inverse maps between
  the four-cells over each such pair and the components of the corresponding
  fibre of the target, with both boundary labels computed explicitly.

### Positive and rectangular comparison (§§7–8)

[PositiveMaps](WeakUnits/PositiveMaps.lean) defines positive operators
in every finite dimension. They are [monic](WeakUnits/PositiveCancellation.lean).
The [least support](WeakUnits/PureSupport.lean) of a positive map out of
a pure shape is pure. [RectangularIndex](WeakUnits/RectangularIndex.lean)
constructs the rectangular functor, with [pure image](WeakUnits/PureShapes.lean).
In dimension four its restriction includes the eight actual
[globular face maps](WeakUnits/RectangularGlobes.lean).

* [GridRecognition](WeakUnits/GridRecognition.lean) gives the exact
  coproduct and product formula inside the strict nerve. It applies
  recursively to the selected [four-dimensional model](WeakUnits/PositiveAmbient.lean).
  The [rectangular restriction](WeakUnits/RectangularNerve.lean)
  is a string of objects with one hom array per adjacent pair. Its
  [face maps](WeakUnits/RowActions.lean) compose the traversed
  [nonempty strings](WeakUnits/RowSegments.lean). Empty rows are constant.
* The preimage of these grids in the assigned-boundary space has the
  [pullback property](WeakUnits/SelectedPullback.lean) and the projection
  to the grids is an [objectwise trivial fibration](WeakUnits/PositivePullback.lean).
  The resulting [positive span](WeakUnits/PositiveLabelling.lean)
  agrees with each lower label. Over each prescribed top boundary the
  [comparison](WeakUnits/PositiveFibre.lean) identifies the actual
  simplices of the corresponding target fibre. The left coordinate
  computes the [component](WeakUnits/PositiveAgreement.lean).
* [Representative.comparison](WeakUnits/RectangularComparison.lean)
  assembles the rectangular labelling, lifting property and globe
  coverage required for recognition. It uses the strict laws and
  the chosen grids above.

### Main theorems on the same recursive source

The following statements all use `Cells.Native.Globular.source 4`.
Its objects have four strict layers meeting the recursive weak-unit
test. Its arrows are strict maps preserving these units.

* [GlobularRepresentation](WeakUnits/GlobularRepresentation.lean),
  `theorem_1_1`, gives a representative, a comparison and an inverse
  up to homotopy. [SelectedTowerCoverage](WeakUnits/SelectedTowerCoverage.lean)
  uses the actual generator labels in the lower layers and the
  equivalence on each last fibre. [SelectedRectangularSpan](WeakUnits/SelectedRectangularSpan.lean)
  identifies the resulting label with the backwards-equivalence span.
  [SelectedRecognition](WeakUnits/SelectedRecognition.lean) applies
  Lemma 8.1 and also gives a comparison recovering the strict label.
* [FourTowerObjects](WeakUnits/FourTowerObjects.lean) and
  [FourTowerArrows](WeakUnits/FourTowerArrows.lean) prove uniqueness and
  existence of the four-layer presentations of objects and maps.
  [FourTowerCategory](WeakUnits/FourTowerCategory.lean) constructs the
  relative isomorphism. [FourTowerRealization](WeakUnits/FourTowerRealization.lean)
  proves equality of the realization functors under that identification.
* [GlobularLocalization](WeakUnits/GlobularLocalization.lean),
  `theorem_1_2`, tests the equivalence on spaces of inverting functors
  into arbitrary complete Segal spaces. It uses the complete Θ₄ target.
  The file also gives the folded comparison and `corollary_15_2` for
  Tamsamani objects. [GlobularPresentations](WeakUnits/GlobularPresentations.lean)
  derives the equivalences on completed relative nerves and on arbitrary
  presentations. [GlobularSections](WeakUnits/GlobularSections.lean)
  supplies relative sections up to natural weak equivalence.
  [GlobularInverses](WeakUnits/GlobularInverses.lean) transports
  comparisons on every small diagram through the isomorphism of
  sources. The resulting two-sided theorems use exactly the same
  functors for the relative nerves, the inverting functor spaces and
  the localized words.

### Arbitrary strings of compatible lifts

Fix one labelled replacement of the realization of each strict object.
[ChosenStrings](WeakUnits/ChosenStrings.lean) allows a common simplex
parameter on every arrow of a composable string. The projection to
ordinary strings admits a section at each string length. Lift the
successive arrows and take composites. Contracting these arrows
independently gives a deformation over the projection that fixes the
section. The section need only respect the parameter direction.
[ChosenProjection](WeakUnits/ChosenProjection.lean) deduces equivalence
on mapping spaces into every fibrant simplicial space.

[ChosenPrism](WeakUnits/ChosenPrism.lean) compares evaluation of the
lifts with the original functor on all strings by one simplicial
homotopy. Both directions of the nerve enter the naturality proof.
The projection covers every marked edge and induces an equivalence
on the unions of components of DK-inverting functors.
[ChosenMappingTest](WeakUnits/ChosenMappingTest.lean) gives a criterion
in each dimension and proves it in dimension four.
[RecursiveNerveLocalization](Geometry/Geometry/RecursiveNerveLocalization.lean)
uses the actual simplicial mapping complexes of truncated models. It
proves the universal property against all complete targets and the
comparison with the Tamsamani localization. In the recursive case
the vertices here are the labelled cylinder replacements.
[RecursiveRepresentatives](WeakUnits/RecursiveRepresentatives.lean)
compares the selected representative after successive unitalizations
and completions directly to the original four-dimensional target.

**Localizing strict enrichments (Theorem 1.2).** The [source](WeakUnits/SuccessiveLocalization.lean)
has enriched functors as arrows. Each object can use its own complete
realization. A normalized prescription on all the arrows is realizable
by one map of complete localizations [exactly when the positive labels
agree in components](Geometry/Geometry/SuccessiveImageCriterion.lean).
The [map with those prescribed values](Geometry/Geometry/SuccessiveExactEdges.lean)
is an equivalence on all spaces of strings. For the successive completions
its value on the selected input of Theorem 1.1 is the specific object
used there. [Reindexing](WeakUnits/SuccessiveRestriction.lean) compares
this action on mapping spaces with the one on the globular source.

**Mapping complexes of the successive realization.** The comparison
[relative to ordinary arrows](WeakUnits/RelativeHomComparison.lean)
applies to any relative source with a transport to the presheaf models.
It respects composition up to homotopy and all constant simplices
strictly. For the enriched source in dimension four the [induced maps](Geometry/Geometry/SuccessiveTheorem.lean)
on the spaces of strings and the actual simplicial mapping complexes
are homotopy equivalences. Their geometric realizations induce isomorphisms
at every base point in all degrees. [Discretization](Geometry/Geometry/SuccessiveDiscreteEquivalence.lean)
retains the specified object and arrow values in Corollary 15.2.

### Specifying the recursive objects in the localization

[PrescribedLocalization](WeakUnits/PrescribedLocalization.lean)
extends the paths given by the weak comparison arrows on objects to
a single homotopy on the completed relative nerve. Its endpoint takes
each original vertex to the prescribed vertex by equality.
[PrescribedRecursiveTheorem](WeakUnits/PrescribedRecursiveTheorem.lean)
applies this to the outputs of the recursion. Every fixed tuple gives
an equivalence of spaces of strings, independent up to homotopy of
how the same vertex paths were extended. Postcomposition with
discretization gives the comparison of Corollary 15.2.

For an arrow, the horizontal and vertical edges of a square give two
factorizations of its diagonal in the homotopy category.
[TransportImageCriterion](Geometry/Geometry/TransportImageCriterion.lean)
uses this relation and the invertibility of the vertical arrows to
test a proposed representative.
[RecursiveArrowClasses](Geometry/Geometry/RecursiveArrowClasses.lean)
identifies the test with equality of the components of the positive
labels. [RecursiveMapTheorem](Geometry/Geometry/RecursiveMapTheorem.lean)
gives a map from the localized mapping space to the original presheaf
mapping complex between the recursive objects. It preserves composition
up to a homotopy on the full product. Geometric realization gives a
homotopy equivalence and the induced isomorphisms of homotopy groups
at every basepoint. Evaluation on a strict functor detects the
recursive DK condition.

### Prescribing the images of all strict arrows

For a fixed assignment on vertices, choose a transformation for each
strict arrow and preserve identities exactly.
[PrescribedEdgeTheorem](WeakUnits/PrescribedEdgeTheorem.lean) proves
that a single map on the complete localization realizes the assignment
exactly if and only if every arrow has the required component in its
fixed-endpoint mapping space. This criterion works for arbitrary
relative categories with the stated closure hypotheses. A path on
each arrow may be taken constant on identities. To assemble the
paths, [OneSkeletonDescent](WeakUnits/OneSkeletonDescent.lean) proves
that different presentations of a simplex of the first skeleton
give the same value. Extend the resulting homotopy, then paste
relative to the original object paths. The new map supplies the
coherence for longer strings.

For recursive targets [PrescribedArrowLabels](Geometry/Geometry/PrescribedArrowLabels.lean)
expresses the criterion solely in terms of the positive labels.
One can use any family of cylinder lifts after normalizing its
values at identities. The preferred choice leaves every
nonidentity arrow unchanged.
[ExactRecursiveTheorem](Geometry/Geometry/ExactRecursiveTheorem.lean)
also makes the comparison into each presheaf mapping complex agree
with the assigned maps on the entire discrete set of strict
functors. This is an equivalence in dimension four, compatible
with composition up to homotopy on products. The specified
vertices and arrows map to their discretizations in
[ExactDiscreteTarget](Geometry/Geometry/ExactDiscreteTarget.lean).

### The discrete base of the recursion

[ZeroSourceIso](WeakUnits/ZeroSourceIso.lean) identifies the category
of strict zero-dimensional towers with the category of sets, including
the weak arrows. The objects contain no extra operations at this level.
[ZeroLocalization](WeakUnits/ZeroLocalization.lean) proves that taking
components is an inverse after localization for both the marked and
the discrete realizations. The projection from the former to the
latter is strictly natural.
[ZeroHomComplex](WeakUnits/ZeroHomComplex.lean) identifies every simplex
of the presheaf mapping complex with an ordinary function.
[DiscreteBaseTheorem](Geometry/Geometry/DiscreteBaseTheorem.lean)
computes the entire mapping space in the localization. Its realized
space of components is homeomorphic to the discrete function set,
each component is contractible, and all positive homotopy groups vanish.

[DiscreteBottomHom](WeakUnits/DiscreteBottomHom.lean) maps the discrete
set of bottom cells into the corresponding hom of the first completed
layer, preserving its positive label exactly. The comparison with the
marked realization is a homotopy fixed on these labels.
[DiscreteBaseRecursion](WeakUnits/DiscreteBaseRecursion.lean) starts at
these sets, uses the same successive completions in every positive
dimension and compares each independently realized lower layer to
the corresponding hom. Arbitrary products of the labels retain
their universal property. In dimension four the specified comparison
of Theorem 1.2 is unchanged.

### The ordinary localization and the classifying diagram in Mathlib

* [WordLocalization](Geometry/Geometry/WordLocalization.lean) proves
  the strict universal property of the word category and makes the
  inclusion an instance of Mathlib’s `Functor.IsLocalization`.
  [PairedLocalizations](Geometry/Geometry/PairedLocalizations.lean)
  exhibits one equivalence between any chosen ordinary localizations,
  with natural isomorphisms for both given comparison functors.
* [WeakStrings](Geometry/Geometry/WeakStrings.lean) takes the wide
  subcategory of functors from the finite ordinal whose transformations
  are objectwise weak. [StringSimplices](Geometry/Geometry/StringSimplices.lean)
  identifies a string of these transformations with a commuting grid.
  [BisimplicialComparison](Geometry/Geometry/BisimplicialComparison.lean)
  proves the isomorphism of bisimplicial sets, including naturality
  in the relative functor.
* [RealizedStringNerve](Geometry/Geometry/RealizedStringNerve.lean)
  identifies the map on realizations with the realization of the nerve
  of postcomposition. [StandardComparisons](Geometry/Geometry/StandardComparisons.lean)
  specializes the results to Theorem 1.2, Proposition 15.1 in every
  dimension and Corollary 15.2. Each direction induces a homotopy
  equivalence in every string degree, a homeomorphism on component
  spaces and isomorphisms on all positive homotopy groups.

### Complete Segal localization for Mathlib simplicial spaces

[DiagramEquivalence](Geometry/Geometry/DiagramEquivalence.lean) gives
an equivalence between the joint-operator model and
`SimplexCategoryᵒᵖ ⥤ SSet`. For arbitrary diagrams A, B and a parameter
simplicial set K, [DiagramMapping](Geometry/Geometry/DiagramMapping.lean)
identifies maps K → Map(A,B) with natural transformations A × K → B.
The product is pointwise and the bijection is natural in all three
variables.

* [VerticalHornLift](WeakUnits/VerticalHornLift.lean) fills each horn
  by moving the simplex and its horn through the pointwise minimum
  with the distinguished vertex. [FibrationComparison](Geometry/Geometry/FibrationComparison.lean)
  identifies the resulting cylinder tests with Mathlib fibrations in
  the space direction. [LiftComparison](Geometry/Geometry/LiftComparison.lean)
  identifies the small trivial fibration tests with lifting against
  every Mathlib monomorphism, equivalently against simplex boundaries.
* [DiagramKan](Geometry/Geometry/DiagramKan.lean) gives Kan complexes
  in every degree and on all mapping spaces into a complete target.
  [RelativeFamilies](Geometry/Geometry/RelativeFamilies.lean) constructs
  the functorial complete Segal reflection and extends arbitrary
  parameterized maps relative to a subobject.
* [ClassifyingPresentation](Geometry/Geometry/ClassifyingPresentation.lean)
  factors the localization of the ordinary Mathlib nerve through the
  classifying diagram of weak strings. Both squares commute with the
  induced maps. [InvertingFamilies](Geometry/Geometry/InvertingFamilies.lean)
  represents families that invert all weak arrows by a Kan subcomplex
  for a complete target. [LocalizationTests](Geometry/Geometry/LocalizationTests.lean)
  proves that restriction to this subcomplex lifts against all monos.
* [MarkedUniversalProperty](Geometry/Geometry/MarkedUniversalProperty.lean)
  gives an exact extension criterion. For any parameter inclusion
  K → L and a prescribed extension over K, an L-family extends to the
  localization precisely if at every parameter vertex it takes each
  weak arrow to the same Mathlib `π₀` class as an identity in degree one.
  The equalities on the original family and on K are strict.

### Homotopy categories and the two comparison maps

[VerticalCategory](Geometry/Geometry/VerticalCategory.lean) constructs a
category of simplicial spaces with hom sets `SSet.π₀ (Mapping A B)`.
[ProjectLocalization](Geometry/Geometry/ProjectLocalization.lean)
proves that the projection localizes at vertical homotopy equivalences.
[ReflectionAdjunction](Geometry/Geometry/ReflectionAdjunction.lean)
then constructs the left adjoint to the full inclusion of complete
objects. For the composite, [CompleteTests](Geometry/Geometry/CompleteTests.lean)
proves Mathlib’s `Functor.IsLocalization` with the following class of
maps. A map A → B belongs to this class exactly when restriction
Map(B,Z) → Map(A,Z) is a homotopy equivalence for every complete Z.
[EqualityOnCompleteTests](Geometry/Geometry/EqualityOnCompleteTests.lean)
also detects equality in the localization by homotopy of the induced
maps on each of these simplicial sets.

[LocalizationResults](Geometry/Geometry/LocalizationResults.lean) gives
both inverse identities for the specified comparisons of Theorem 1.2,
Proposition 15.1 and Corollary 15.2. The ordinary localization of
simplicial spaces records equalities of morphisms. At the level of
mapping spaces the identities are witnessed by homotopies, on the
weak-arrow-inverting subcomplexes, on maps from the classifying
diagrams into complete targets, and on maps from their completions
into arbitrary targets. The higher universal property is the one in
[MarkedUniversalProperty](Geometry/Geometry/MarkedUniversalProperty.lean).

### Localized morphisms with both endpoints fixed

[MappingComparisons](WeakUnits/MappingComparisons.lean) compares
the spaces of arrows from the image of x to the image of y. The proof
factors an equivalence of fibrant diagrams through its mapping path
object. Both trivial projections remain equivalences on every fixed
tuple of vertices. The same argument applies to any two complete
presentations satisfying the marked universal property.

[SegalVertexFibration](Geometry/Geometry/SegalVertexFibration.lean)
exhibits the joint vertex map as a Kan fibration and its fibre as a
Mathlib pullback. [LocalizedMappingSpaces](Geometry/Geometry/LocalizedMappingSpaces.lean)
identifies the comparison on that fibre with the restriction of the
specified functor. [MappingResults](Geometry/Geometry/MappingResults.lean)
applies this to Theorem 1.2, Proposition 15.1 and Corollary 15.2 in
both directions. For each pair of objects and for strings of every
length the induced map is a simplicial homotopy equivalence, gives
a bijection on components and an equivalence of fundamental groupoids,
and realizes to a homotopy equivalence with the indicated maps on all
based homotopy groups. These mapping spaces are computed inside the
complete Segal localizations of the relative categories.

### The homotopy categories of the localizations

[FixedSegalMap](WeakUnits/FixedSegalMap.lean) proves that restricting a
simplex to its consecutive edges is a trivial fibration on each strict
tuple fibre. It derives the hypothesis of the one-dimensional
discretization theorem from the complete Segal tests.
[DiscreteRow](Geometry/Geometry/DiscreteRow.lean) then proves Mathlib’s
`IsStrictSegal` and `Quasicategory` for the horizontal simplicial set
of the components of those fibres.

[QuasiHomotopyCategory](Geometry/Geometry/QuasiHomotopyCategory.lean)
identifies Mathlib’s path and single-edge constructions on every
2-truncated quasicategory. A strict Segal simplicial set has exactly one
edge representing each morphism. In the present construction these edges
are precisely π₀ of the corresponding mapping space.
[ClassNaturality](Geometry/Geometry/ClassNaturality.lean) proves that
the bijections commute with the given functors. Vertical homotopies
give natural isomorphisms by extension along the two vertices of the
walking isomorphism. [HomotopyComparison](Geometry/Geometry/HomotopyComparison.lean)
constructs the equivalences on homotopy categories in Theorem 1.2,
Proposition 15.1 and Corollary 15.2. The theorem `map_hom` includes
the endpoint identifications for the original objects.

### Horizontal quasicategories before taking components

[SegalInnerHorns](WeakUnits/SegalInnerHorns.lean) obtains trivial
restriction along each inner horn from Segal restriction by induction
on the dimension and on the set of attached faces. The lifting result
allows an arbitrary simplicial parameter. In Mathlib,
[UnderlyingQuasicategory](Geometry/Geometry/UnderlyingQuasicategory.lean)
proves that every row and every horizontal simplicial set of maps from
a fixed parameter is a quasicategory.

[QuasicategoryComparisons](Geometry/Geometry/QuasicategoryComparisons.lean)
uses the two functors of Theorem 1.2, Proposition 15.1 and Corollary 15.2
on the actual zero rows of the completed classifying diagrams.
Their composites are related to the identities by maps with parameter
the nerve of the walking isomorphism. Precomposition therefore induces
an equivalence on the homotopy categories of the internal homs into
every quasicategory. The proof also works with other complete Segal
presentations and compatible choices of extensions.
[QuasiUnit](Geometry/Geometry/QuasiUnit.lean) constructs the natural map
from the ordinary nerve to the zero row. It proves inversion of the
marked edges and factors the resulting functor through the ordinary
localization by words. The mapping universal property used here is
formulated for complete Segal targets.

### Mapping spaces of the underlying quasicategories

[EndpointMappingSpace](Geometry/Geometry/EndpointMappingSpace.lean) identifies
the Kan complex of arrows from `x` to `y` in a quasicategory `X` by a
pullback of the source and target map from the internal hom
`Fun(Δ[1], X)` over the ordered pair `(x, y)`.
[SimplexEvaluation](Geometry/Geometry/SimplexEvaluation.lean)
classifies arbitrary simplicial families with fixed vertices.
[FixedVertexPullback](Geometry/Geometry/FixedVertexPullback.lean) gives
the analogous pullback for any simplex dimension.

For a complete Segal space, [HorizontalNerve](Geometry/Geometry/HorizontalNerve.lean)
compares it to the rectangular nerve of its horizontal row by two natural
DK equivalences through the nerve of its diagonal.
[HorizontalFibreMaps](Geometry/Geometry/HorizontalFibreMaps.lean) proves
strict naturality of both legs on fixed-vertex fibres.
[DirectHorizontalComparison](Geometry/Geometry/DirectHorizontalComparison.lean)
uses one retraction for the entire space. The resulting map is a simplicial
homotopy equivalence, natural up to simplicial homotopy.
It preserves the original arrows on the nose.

[DirectQuasiMapping](Geometry/Geometry/DirectQuasiMapping.lean) applies
this map to the original objects of a localization.
[ArrowWords](Geometry/Geometry/ArrowWords.lean) identifies its action on
components with localization by words, including generators, identities
and composition. [QuasiMappingResults](Geometry/Geometry/QuasiMappingResults.lean)
gives the full comparisons for Theorem 1.2, Proposition 15.1 and
Corollary 15.2. They include the maps of the arrow fibres for arbitrary
vertices of the localized quasicategories, with their induced maps on
homotopy groups after realization.

### The walking point in a quasicategorical localization

[TerminalWalkingPoint](Geometry/Geometry/TerminalWalkingPoint.lean)
proves that the image of `J_m` is terminal for every finite dimension
and every quasicategorical localization in the universe of the nerve.
For each vertex, the Kan complex of arrows to this image admits a
simplicial contraction, and its geometric realization is contractible.

[DirectedLocalization](Geometry/Geometry/DirectedLocalization.lean)
extends a natural transformation along a monomorphic localization with
both endpoint functors prescribed. Applied to the arrows into a terminal
object, it gives a prism on the localized quasicategory.
[TerminalSlide](Geometry/Geometry/TerminalSlide.lean) uses the minimum
on the simplicial interval to give two homotopies with endpoints fixed.
[QuasiTerminalLocalization](Geometry/Geometry/QuasiTerminalLocalization.lean)
transports the conclusion across a weak arrow and a change of localization.

### Changing the localization models

[IndependentTheorems](Geometry/Geometry/IndependentTheorems.lean)
gives Theorem 1.2, Proposition 15.1 and Corollary 15.2 for all choices
of quasicategorical localizations in the universe of the two nerves.
The statement [Independent](Geometry/Geometry/IndependentComparison.lean)
keeps the two relative functors fixed. Both have extensions and each
extension is unique up to an invertible transformation. For any two
choices whose squares commute up to such transformations, the extensions
are inverse equivalences. [AllDiagramFibres](Geometry/Geometry/AllDiagramFibres.lean)
also applies the induced maps to fixed-vertex spaces of diagrams of
any shape and of functors into any quasicategory in that universe.

[PairEdge](Geometry/Geometry/PairEdge.lean) reads the edge at a vertex
of the mapping space. This gives [a bijection on vertices](Geometry/Geometry/MappingSpaceVertices.lean)
before imposing fibrancy. In a quasicategory the connected components
are [the morphisms of Mathlib's homotopy category](Geometry/Geometry/MappingSpaceClasses.lean).
The formula [commutes with functors](Geometry/Geometry/MappingSpaceAction.lean).
[ChosenHomotopyCategory](Geometry/Geometry/ChosenHomotopyCategory.lean)
recovers ordinary localization for each choice of quasicategorical model.

For all pairs of original objects, [ChosenWords](Geometry/Geometry/ChosenWords.lean)
gives one family of homotopy equivalences from the Segal fibres to the
new mapping spaces. Each generating arrow maps to its prescribed edge.
On components this family acts by the ordinary localization functor on
every word. [ChoiceHomotopy](Geometry/Geometry/ChoiceHomotopy.lean) proves
independence up to homotopy of the strict extensions from the canonical
model. [ChoiceNaturality](Geometry/Geometry/ChoiceNaturality.lean) proves
naturality up to homotopy with both endpoints fixed when the square of
localization units commutes strictly.

### Strict comparisons of small diagrams

[StrictDiagramSpan](Geometry/Geometry/StrictDiagramSpan.lean)
proves Proposition 12.3 for ordinary functors on any small mathlib category.
The labellings are natural transformations on the pure site, with the
rectangular comparison of §9 tested separately at each value. The two
sides may use different presentations of each value. The proof also
gives the natural path extensions in Lemma 12.1.

[EmptyAtTerminal](Geometry/Geometry/EmptyAtTerminal.lean) and
[RestrictFibrant](Geometry/Geometry/RestrictFibrant.lean) justify
the auxiliary terminal object used internally. On the original pure
site [JointPureTarget](Geometry/Geometry/JointPureTarget.lean)
constructs the common injective target of a diagram of complete Θ₄
models. The unit is a natural monomorphism and a homotopy equivalence
at every index and every shape.

[StrictSpanTheorem](Geometry/Geometry/StrictSpanTheorem.lean)
transports the span to the cell source used for the mapping cylinders.
Both legs are strict, and the middle diagram sends exactly the same
arrows of the index to DK equivalences as either side.
[SpanAfterLocalization](Geometry/Geometry/SpanAfterLocalization.lean)
compares the entire diagrams under every ordinary or quasicategorical
functor that inverts the weak maps.

[CommonDiagramTarget](WeakUnits/CommonDiagramTarget.lean) extends the
construction to a zigzag of any finite length. It keeps the maps from
both endpoints into a common injectively fibrant diagram. Thus two
strict diagrams admit a single natural DK span precisely when their
realizations are joined by a zigzag of objectwise weak equivalences.
The [default challenge](StrictThetaChallenge.lean) includes this
criterion with an arbitrary marking on the small category. The middle
object in the statement must itself be a relative functor.

[CylinderDiagramPaths](Geometry/Geometry/CylinderDiagramPaths.lean)
proves the same criterion in mathlib functor categories. One can test
the zigzag using the cylinder realization, the complete grid or the
Tamsamani diagram of sets.
[CylinderDiagramSections](Geometry/Geometry/CylinderDiagramSections.lean)
gives a representative for each diagram in these models. Its uniqueness
is up to a single strict span. In particular the span comparing a
diagram to the section of its cylinder realization gives a homotopy
after any quasicategorical localization of the source.

### Localizing categories of diagrams

Fix a small category and any collection of its arrows. Consider all
functors taking those arrows to weak equivalences. Morphisms are all
natural transformations, with the objectwise weak equivalences marked.
The comparison functors in §§13 and 15 still give inverse equivalences
after localizing these relative categories.

* [RelativeDiagramProduct](WeakUnits/RelativeDiagramProduct.lean) marks
  the two axes separately. [DiagramTransformations](WeakUnits/DiagramTransformations.lean)
  proves that grouping a product diagram by rows is a strict isomorphism
  of relative categories. This works even for an empty index or a marking
  omitting identities.
* [DiagramProductSpans](WeakUnits/DiagramProductSpans.lean) and
  [RelativeDiagramInverses](WeakUnits/RelativeDiagramInverses.lean)
  transport a common refinement and a diagram inverse pair, respectively.
  In the source we use a single comparison on the product index.
  In the target we postcompose by the global zigzag.
* [RelativeFunctorCategory](Geometry/Geometry/RelativeFunctorCategory.lean)
  identifies this category with a full subcategory of the mathlib functor
  category. [FunctorCategoryAction](Geometry/Geometry/FunctorCategoryAction.lean)
  checks postcomposition on objects and natural transformations, and
  commutation with restriction along a change of index.
* [LocalizedFunctorEquivalence](Geometry/Geometry/LocalizedFunctorEquivalence.lean)
  gives paired comparisons for arbitrary ordinary localizations. In
  [CylinderFunctorCategories](Geometry/Geometry/CylinderFunctorCategories.lean)
  the three comparisons apply in every quasicategorical localization model.
  [CylinderDiagramMapping](Geometry/Geometry/CylinderDiagramMapping.lean)
  fixes both endpoint diagrams and proves equivalences of mapping spaces.
  Two transformations have the same class exactly when their images do.

This strengthens the small diagram argument in §13. The statement concerns
the localization of strict diagrams. It makes no identification with
a category of all homotopy coherent diagrams in the localized target.

### The same realization for representation, localization and the Tamsamani comparison

[CylinderPresentationTheorems](Geometry/Geometry/CylinderPresentationTheorems.lean)
uses the completed pushout of §7 on the source described by the cell
tests of §14. The representative of a complete Θ₄-space is the value
of the inverse relative functor there. The two comparison maps are
pointwise equivalences and are natural on components of the mapping
spaces. [CylinderLocalization](Geometry/Geometry/CylinderLocalization.lean)
identifies the full subcategory by the top hom fibres in any localization
of the ambient complete models. [CylinderTamsamani](Geometry/Geometry/CylinderTamsamani.lean)
compares this same realization with Tamsamani completion over one full
subcategory of the fourfold target.

[CylinderOnGenerators](Geometry/Geometry/CylinderOnGenerators.lean)
computes the restriction of every original arrow on the classifying
diagram. Its vertex is the composite of the strict nerve map with the
target labelling. [CylinderAtEndpoints](Geometry/Geometry/CylinderAtEndpoints.lean)
gives the comparison from the actual fixed-endpoint fibre of any
quasicategorical localization in the indicated universe. The triangle
with the classifying diagram commutes up to simplicial homotopy in
the equivalence relation generated by cylinder homotopies. Each
comparison gives an equivalence of fundamental groupoids and induces
isomorphisms on all based homotopy groups after realization.
[CylinderClasses](Geometry/Geometry/CylinderClasses.lean)
computes every word independently of the comparison choices. Two
strict maps become equal in the ordinary localization exactly when
their rectangular marked labellings lie in the same component.

### Coproducts, products and recursive rows

[CompleteSmallFamilies](Geometry/Geometry/CompleteSmallFamilies.lean)
proves closure of complete Θₙ-spaces under arbitrary small coproducts
and products. The canonical map from the coproduct of realizations
to the realization of the marked coproduct is a pointwise weak
equivalence. The [product criterion](Geometry/Geometry/CompleteFamilyComparison.lean)
characterizes when the projection maps give a pointwise weak
equivalence for every reindexing of a marked family. The recursive
unit test implies this condition at each layer.

For each string of objects, take the marked product of its successive
hom diagrams. The [row presentation](Geometry/Geometry/RowPresentation.lean)
compares realization of the marked coproduct over strings with the
normalized Segal table. Its intermediate diagram is the coproduct of
the realizations of the individual products. Both maps commute with
all injective ordinal maps, including the maps to degree zero where
normalization replaces the empty product by a point.
[RealizedRows](Geometry/Geometry/RealizedRows.lean) also compares each
degree with the coproduct of the products of the completed homs.
[CylinderRowsTheorem](Geometry/Geometry/CylinderRowsTheorem.lean)
specializes the natural span to every recursive tower, identifies each
string label and gives a natural isomorphism after applying any functor
inverting pointwise equivalences.

### Mapping cylinders for the weak units

[CylinderRealization](Geometry/Geometry/CylinderRealization.lean)
gives Proposition 7.4 for all finite dimensions. The source of the
construction is the ordinary left Kan extension of the positive nerve.
[IndividualCylinders](Geometry/Geometry/IndividualCylinders.lean)
attaches a separate mapping cylinder of the globe collapse to each
marked image, using the coproduct over all dimensions and all marks.
[MappingYoneda](Geometry/Geometry/MappingYoneda.lean) identifies
restriction to its free end with the corresponding degeneracy after
projection. The inclusions are monic, so the gluing theorem applies.
[CylinderReindexing](Geometry/Geometry/CylinderReindexing.lean)
allows several marks to map to the same marked vertex.

[StrictCylinderFunctor](Geometry/Geometry/StrictCylinderFunctor.lean)
exhibits the completed pushout as a functor on marked positive diagrams.
A natural isomorphism compares this presentation with the realization
used in the localization theorem. Its unit agrees with the prescribed
labelling. [CylinderComparisons](Geometry/Geometry/CylinderComparisons.lean)
proves the simplicial and topological mapping tests on the positive,
pure and rectangular sites. The map to the marked subspace is a trivial
fibration with a fibrewise deformation after realization.
[CylinderDetection](Geometry/Geometry/CylinderDetection.lean)
transports top truncation and the equivalence test through the same
natural isomorphism.

### Recursive realization on strict maps

[LayerRealization](WeakUnits/LayerRealization.lean) takes the target
constructed from the rows, the adjoined units and completion at each
successor stage. For a pair of named objects,
[IndependentLayerHoms](WeakUnits/IndependentLayerHoms.lean) identifies
its hom object with the realization chosen recursively for the lower
tower. The comparison is pointwise invertible up to homotopy and its
component is determined by the common source. At height zero the
marked realization provides the base.

For each such target the comparison from the marked realization can be
replaced by a monomorphism using a mapping cylinder and fibrant
replacement. [DisplayedRealization](WeakUnits/DisplayedRealization.lean)
retains the labels under the comparison back to the chosen target.
[ReplacementArrows](WeakUnits/ReplacementArrows.lean) gives the
simplicial set of strict functors equipped with a compatible arrow
of the enlarged targets. Projection to the discrete set of strict
functors is a trivial fibration. Composition is strictly associative
and unital there. After returning to the chosen targets,
[RecursiveRealizationTheorem](WeakUnits/RecursiveRealizationTheorem.lean)
gives the action on components, determined by the positive labels.

[RecursiveCylinderTheorem](Geometry/Geometry/RecursiveCylinderTheorem.lean)
compares this action with the presheaf colimit construction. Continuous
families of lifts through the two trivial fibrations, for arrows and
for restriction to labels, have contractible spaces of choices. Over
each simplex degree the relative category allowing all replacements
projects to the strict source by a localization equivalence. In
dimension four evaluation also gives a localization equivalence to
simplex families of truncated models.

### Attaching globes to an arbitrary free skeleton

[FreeTowerPushouts](Geometry/Geometry/FreeTowerPushouts.lean) proves
Theorem 1.3 for all three stages on the iterated wreath site. The data
for a stage are the lower nerve and the two faces of each generator.
[BoundaryFromFaces](Geometry/Geometry/BoundaryFromFaces.lean) shows
that these data determine the entire attaching map. The same source
works for every free solution with those faces.

[InertSegalCriterion](Geometry/Geometry/InertSegalCriterion.lean)
identifies core locality of injectively fibrant diagrams with the
derived right Kan unit on inert globes. It treats both the full
and the pure site. [InertPastingTheorem](Geometry/Geometry/InertPastingTheorem.lean)
applies this criterion to any choice of the boundary pushout.
For a target satisfying the derived unit test, the mapping complex
of the comparison is a trivial fibration after injective replacement.
The extension equations hold for actual natural transformations
with arbitrary simplicial parameters.

[GlobeAmalgamation](Geometry/Geometry/GlobeAmalgamation.lean) uses
Mathlib's coproducts and pushout in precisely the order of the paper.
[UniversalAmalgamation](Geometry/Geometry/UniversalAmalgamation.lean)
identifies the comparison on the lower nerve and each generating globe.
It is monic. Restriction into a fibrant Segal object is a trivial
fibration, with a fibrewise deformation after geometric realization.
The comparison becomes an objectwise weak equivalence both after
Segalification and after completion.
[SegalPresheaves](Geometry/Geometry/SegalPresheaves.lean) also gives
the two successive localization properties on quasicategories.

[InvariantPushouts](Geometry/Geometry/InvariantPushouts.lean) proves
homotopy invariance for maps of spans with a monic leg on each side.
Mapping into a fibrant target gives pullbacks of Kan complexes along
fibrations. A comparison of the three inputs by weak equivalences
induces a weak equivalence of the pushouts. This applies to objectwise
weak equivalences and to equivalences tested against any of the
presented classes of models.
[HomotopyAmalgamation](Geometry/Geometry/HomotopyAmalgamation.lean)
specializes the comparison to the attaching square.

### Recognizing zero-truncated fibres by spheres

A Kan complex is a zero type exactly when every simplicial map
from the boundary of a simplex of dimension at least two is freely
nullhomotopic. The vertex of the constant map may vary with the map.
[SphericalExtension](WeakUnits/SphericalExtension.lean) lifts the
homotopy through the restriction of function complexes, so the filler
has the original boundary.
[SphericalTruncation](WeakUnits/SphericalTruncation.lean) supplies the
converse and [FreeSphereTest](Geometry/Geometry/FreeSphereTest.lean)
uses the standard boundaries in mathlib. This includes the empty complex.

For any simplicial set `K` and zero type `L`, the canonical map
from the internal hom to the discrete set of functions from π₀ K to
π₀ L is a trivial fibration.
[ComponentFunctionSpace](WeakUnits/ComponentFunctionSpace.lean)
constructs it on simplices and
[InternalComponents](Geometry/Geometry/InternalComponents.lean)
identifies its value on each map with the induced map on components.
[MappingClassNaturality](Geometry/Geometry/MappingClassNaturality.lean)
proves naturality of the resulting bijection in both variables.

[SphericalRepresentation](Geometry/Geometry/SphericalRepresentation.lean)
shows that a complete Θ₄-space has a strict representative precisely
when every fixed top fibre passes the sphere test. One can instead test
the projection to components for weak equivalence, or test all internal
homs as above. [SphericalPresentations](Geometry/Geometry/SphericalPresentations.lean)
carries these criteria to the essential images in Theorem 1.2 and
Proposition 15.1. The iterated comparison uses every pair of endpoints
in each direction and works in every finite dimension.

### The full target defined by top fibres

[FullPresentationTheorems](Geometry/Geometry/FullPresentationTheorems.lean)
uses two predicates on complete objects. The Θ predicate tests each
top fibre over a prescribed parallel pair. The multifold predicate
uses the corresponding condition on top hom spaces.
[TargetProperty](Geometry/Geometry/TargetProperty.lean) takes the full
subquasicategory on objects equivalent to an object with that property,
in any localization of the unrestricted complete models.

[FullTargetUnit](Geometry/Geometry/FullTargetUnit.lean) factors the map
of ordinary nerves uniquely through this subcategory. The factor itself
is a localization. [ArbitraryImage](Geometry/Geometry/ArbitraryImage.lean)
and [ImageByComparison](Geometry/Geometry/ImageByComparison.lean) give
the test on arbitrary representatives and on functors induced between
chosen models. [FullTupleIsomorphism](Geometry/Geometry/FullTupleIsomorphism.lean)
and [IsomorphicTuples](Geometry/Geometry/IsomorphicTuples.lean) identify
the fixed-vertex fibres of each full inclusion, including diagrams of
arbitrary shape. [FullImageFibres](Geometry/Geometry/FullImageFibres.lean)
deduces the mapping-space comparisons in the ambient category.

[IntrinsicPresentation](Geometry/Geometry/IntrinsicPresentation.lean)
combines Theorems 1.1 and 1.2 for one realization on the intrinsic cell
source. A strict arrow passes the cellwise DK test exactly when its
image becomes invertible in the unrestricted target.
[CorollaryOverGrid](Geometry/Geometry/CorollaryOverGrid.lean) identifies
both units of Corollary 15.2 over the same full fourfold target.
[TrianglesGiveInverses](Geometry/Geometry/TrianglesGiveInverses.lean)
recovers the two inverse identities from the comparison triangles.

### Comparing the two homotopy categories

The horizontal simplicial set maps naturally to the simplicial set of
components of the fixed tuple fibres. For a vertical path between two
edges with stationary endpoints, [FixedPathTriangle](WeakUnits/FixedPathTriangle.lean)
deforms the long edge of a degenerate triangle while fixing its two
short edges. The resulting triangle proves equality in Mathlib's
homotopy category. Conversely the map to fibre components distinguishes
the classes, since the target is strict Segal.

[HorizontalCategory](Geometry/Geometry/HorizontalCategory.lean)
proves that this functor is bijective on objects and on every hom set.
[QuasiHomSets](Geometry/Geometry/QuasiHomSets.lean) identifies the hom
sets between the original objects in the *zero row* with π₀ of their
localized mapping spaces. It proves compatibility with both the
discretization equivalence and the action of each relative functor.
[QuasiWordSquare](Geometry/Geometry/QuasiWordSquare.lean) gives the
strictly commuting square between the induced functors on words and
on the zero-row homotopy categories.

### Equivalences and coherent inverses in quasicategories

[SpecialHorn](Geometry/Geometry/SpecialHorn.lean) proves Joyal's first
outer horn lifting theorem for inner fibrations between quasicategories.
It suffices for the leading edge to be an isomorphism in the homotopy
category. The proof uses the right fibration argument in
[Rezk, *Stuff about quasicategories*, §28](https://ncatlab.org/nlab/files/RezkQuasicategories.pdf#page=67).
It adjoins a final vertex to the ordinal indexing a simplex. Forgetting
that vertex, including the relative construction, gives a right
fibration. Iterating this operation reduces the problem to lifting
an isomorphism with specified source.

[CoherentInverses](Geometry/Geometry/CoherentInverses.lean) proves that
an edge is an isomorphism in the homotopy category exactly when it
extends across Mathlib's `SSet.coherentIso`. It lifts such extensions
over a specified base diagram. The alternating simplex argument uses
the parity and rigidity lemmas of the proof library.
[DetectEquivalences](Geometry/Geometry/DetectEquivalences.lean) deduces
that the weak edges in the complete Segal model coincide with these
isomorphisms on the horizontal row.

[CategoricalCriterion](Geometry/Geometry/CategoricalCriterion.lean)
makes the internal hom test equivalent to having a simplicial inverse
up to two families parametrized by the walking isomorphism. Mathlib's
inner anodyne pushout product theorem supplies the quasicategory
structure on the internal homs.
[QuasiFunctorResults](Geometry/Geometry/QuasiFunctorResults.lean)
gives the two-sided comparisons on functor quasicategories in both
variables for Theorem 1.2, Proposition 15.1 and Corollary 15.2.

### Pointwise equivalences and relative extension

[PointwiseIsomorphisms](Geometry/Geometry/PointwiseIsomorphisms.lean)
proves `Joyal.componentwise` for every simplicial set `Y` and every
quasicategory `X`. An edge of `X^Y` represents an isomorphism precisely
when its evaluation at each vertex of `Y` does. The proof filters
the prism over a simplex by its top-dimensional simplices, identifies
the last attaching horn and applies the special outer horn theorem.
It then contracts the family of invertible edges over its source.
Transposing this contraction gives a natural isomorphism on homotopy
categories that detects invertibility of the given edge.

[CoherentRestriction](Geometry/Geometry/CoherentRestriction.lean)
proves that families of coherent inverses extend relative to every
simplicial subset when the underlying invertible edges are specified.
[RestrictionIsofibration](Geometry/Geometry/RestrictionIsofibration.lean)
proves that restriction of diagrams along a monomorphism is an inner
fibration and lifts isomorphisms at either endpoint.

### From a quasicategory to a complete Segal space

[RectangularNerve](Geometry/Geometry/RectangularNerve.lean) takes a
quasicategory `T` to the bisimplicial set of grids in `T` whose vertical
edges are isomorphisms in the homotopy category.
[DiagonalAdjunction](Geometry/Geometry/DiagonalAdjunction.lean)
identifies maps into this nerve with maps from the diagonal carrying
vertical edges to isomorphisms. The correspondence is natural on both
sides. [RectangularFibrancy](Geometry/Geometry/RectangularFibrancy.lean)
proves the cylinder extension property with a prescribed side and end.

[SpineFromHorns](WeakUnits/SpineFromHorns.lean) recovers relative spine
lifting from relative inner horn lifting.
[SpineAnodyne](Geometry/Geometry/SpineAnodyne.lean) packages the
inclusion of consecutive edges as a Mathlib inner anodyne extension.
[RectangularCompletion](Geometry/Geometry/RectangularCompletion.lean)
proves the Segal and completeness tests for arbitrary small parameter
inclusions. The horizontal zero row is naturally isomorphic to `T`,
and the weak arrows on that row correspond to isomorphisms.

### The diagonal and the horizontal row

[DiagonalCoend](WeakUnits/DiagonalCoend.lean) constructs the left Kan
extension along the diagonal by a quotient. Its projection to the
vertically constant diagram admits a contraction in each horizontal
degree. [LayerwiseResolution](WeakUnits/LayerwiseResolution.lean)
allows different inverses in different degrees.
[DiagonalRetraction](WeakUnits/DiagonalRetraction.lean) uses this to
produce the two homotopies needed to compare the rows.

[DiagonalFilling](WeakUnits/DiagonalFilling.lean) extends a diagonal
inner horn in two steps. It first replaces pairs missing a common
face by the whole strip over the horizontal horn. The horizontal
inner horn theorem with parameters finishes the construction.
[DiagonalQuasicategory](Geometry/Geometry/DiagonalQuasicategory.lean)
proves that the diagonal is a quasicategory. It uses Mathlib's Kan
inverse edges to invert the vertical arrows.
[DiagonalEquivalence](Geometry/Geometry/DiagonalEquivalence.lean)
proves that the horizontal inclusion is a categorical equivalence.
[HorizontalTesting](Geometry/Geometry/HorizontalTesting.lean)
extends maps on the horizontal row to the diagonal with exact
agreement on that row.

### Localization tested by functor quasicategories

For a relative category `C : Ordinary.Relative.{1,0}` with multiplicative
weak arrows, [QuasiUniversalProperty](Geometry/Geometry/QuasiUniversalProperty.lean)
proves that `quasiUnit C` exhibits the horizontal row of the complete
Segal presentation as the localization of the ordinary nerve. For every
quasicategory `T : SSet.{1}`, restriction has a strict section and is a
categorical equivalence onto the full subquasicategory of diagrams
sending the marked arrows to equivalences. The proof tests extensions
with values in diagram quasicategories and uses pointwise detection
of equivalences to pass to families.

[UniversalComparison](Geometry/Geometry/UniversalComparison.lean)
applies the result to the actual relative functors of Theorem 1.2,
Proposition 15.1 in each finite dimension and Corollary 15.2.
The localization squares in both directions commute strictly.
Precomposition in the two directions gives inverse equivalences of
the full subquasicategories for every such target.

### Ordinary words and components of the localized mapping spaces

[HomotopyWords](Geometry/Geometry/HomotopyWords.lean) proves that the
canonical functor `fromWords C` from the quotient by the word relations
to the homotopy category of the horizontal quasicategory is an
equivalence. Its inverse is obtained by extending the nerve of the
word inclusion. The composite starting from words is the identity
strictly. The composite in the other direction is naturally isomorphic
to the identity. This makes the original functor `intoHo C` a
Mathlib localization.

[WordComponents](Geometry/Geometry/WordComponents.lean) identifies words
from `x` to `y` modulo the defining equations with the components of
the localized mapping space. The identification preserves identities
and composition and is natural for every relative functor.

[DiagramSaturation](WeakUnits/DiagramSaturation.lean) uses evaluation
in the category of simplicial homotopy classes to detect invertibility.
[ExactLocalization](Geometry/Geometry/ExactLocalization.lean) applies
this test in each finite dimension to the strict, Θ, complete
multisimplicial and Tamsamani models. For each original arrow, being
weak is equivalent to invertibility in the word localization, to
invertibility in the homotopy category, to having a coherent inverse
after localization and to inversion by every marked diagram in a
quasicategory of the stated universe.

### Independence of the complete Segal presentation

[HorizontalDescent](Geometry/Geometry/HorizontalDescent.lean)
proves that maps from a vertically fibrant object to a complete Segal
space are detected up to homotopy on the horizontal row. Every map of
horizontal rows lifts up to a walking isomorphism. The proof turns the
vertical coordinate into a diagram direction, applies the comparison
of the two diagonals and uses completeness to convert walking
isomorphisms into vertical homotopies. Between complete Segal spaces
a map is a homotopy equivalence exactly when its horizontal row is a
categorical equivalence.

[RecoverPresentation](Geometry/Geometry/RecoverPresentation.lean)
recovers the complete Segal space from the rectangular nerve of its
horizontal row, with the comparison fixed on that row and natural up
to homotopy. [LocalizationCriteria](Geometry/Geometry/LocalizationCriteria.lean)
proves the equivalence of the marked complete Segal presentation test
and the functor quasicategory test for any complete candidate and any
source marking containing identities. For arbitrary relative functors
between the multiplicatively marked categories, it also proves that
the comparison is an equivalence exactly when precomposition induces
categorical equivalences on the full inverting functor quasicategories
for every target.

### Truncation as a full subquasicategory

[EssentialImage](Geometry/Geometry/EssentialImage.lean) proves that the
localization map is essentially surjective. [FullRelativeImage](Geometry/Geometry/FullRelativeImage.lean)
descends a natural transformation from the identity to a relative
retraction. When the unit is weak on the image and the comparison on
the smaller category is weak, the induced map is an equivalence onto
the full subquasicategory on its essential image. For saturated source
markings the unit detects this image on the original objects.

[PresentedRetracts](WeakUnits/PresentedRetracts.lean) proves that an
injectively fibrant diagram satisfies a presented condition precisely
when its reflection unit is a pointwise homotopy equivalence.
[PresentedFullImage](Geometry/Geometry/PresentedFullImage.lean) and
[FullGridImage](Geometry/Geometry/FullGridImage.lean) prove the
full-subcategory statement for nested classes of local objects.

[FullThetaTarget](Geometry/Geometry/FullThetaTarget.lean) realizes
Theorem 1.2 inside the localization of all complete Θ₄-spaces.
[FullGridTarget](Geometry/Geometry/FullGridTarget.lean) proves Proposition
15.1 inside the localization of all complete n-fold Segal spaces on
the product of simplex categories. In both constructions the full
subquasicategory is detected exactly by top truncation.
[FullTargetComparison](Geometry/Geometry/FullTargetComparison.lean)
proves Corollary 15.2 through the common full subquasicategory in
dimension four and compares both directions with the original functors
by explicit walking isomorphisms.

### Localizing all simplicial presheaves

[DiagramKanModel](WeakUnits/DiagramKanModel.lean) takes a functorial Kan
replacement at each index. [DiagramWeakDetection](WeakUnits/DiagramWeakDetection.lean)
then applies injective replacement. A map of arbitrary diagrams is an
objectwise weak equivalence exactly when restriction on mapping spaces
is a homotopy equivalence for every injectively fibrant target.
[DerivedModelTest](WeakUnits/DerivedModelTest.lean) detects local objects
on any injectively fibrant representative of that weak homotopy type.

[ReflectiveLocalization](Geometry/Geometry/ReflectiveLocalization.lean)
applies the reflection test to diagrams valued in functor quasicategories.
[ReflectedArrows](Geometry/Geometry/ReflectedArrows.lean) proves the test
for a relative reflection sending its unit to weak equivalences. Inverting
just the unit components, the original arrows sent to weak equivalences,
or all edges sent to isomorphisms gives the same localization.
[FullReflection](Geometry/Geometry/FullReflection.lean) identifies its
projection to the full essential image.

[PresheafWeakMaps](Geometry/Geometry/PresheafWeakMaps.lean) and
[PresheafImage](Geometry/Geometry/PresheafImage.lean) start with the
objectwise localization of the entire functor category.
[PresheafLocalization](Geometry/Geometry/PresheafLocalization.lean)
realizes the local diagrams as a full subquasicategory and proves the
universal property of its reflector at the specified mapping tests.
This applies to Θₙ-spaces and to top truncation among complete models.
[GridPresheaves](Geometry/Geometry/GridPresheaves.lean) and
[GridProjection](Geometry/Geometry/GridProjection.lean) do the same on
the actual product of simplex categories. Theorem 1.2 and Proposition
15.1 therefore also have targets inside these two unrestricted diagram
localizations.

### Morphism classes computed in the original mapping spaces

[PresheafWords](Geometry/Geometry/PresheafWords.lean) and
[PresheafWordReduction](Geometry/Geometry/PresheafWordReduction.lean)
reduce every localized word with local target to a single natural
transformation. Two such representatives agree after localization
exactly when they lie in the same component of the mapping space.
[LocalMappingComponents](Geometry/Geometry/LocalMappingComponents.lean)
and [ModelHomotopyClasses](Geometry/Geometry/ModelHomotopyClasses.lean)
identify these components with those of the localized mapping spaces,
preserving identities and composition. The functor taking components
is itself an ordinary localization on the full subcategory of models.
[SourceMappingClasses](Geometry/Geometry/SourceMappingClasses.lean)
transports this calculation along a functor fully faithful on localized
words and checks compatibility with the induced map of homotopy fibres.
[RealizedMorphisms](Geometry/Geometry/RealizedMorphisms.lean) applies
it to both strict sources in dimension four and the Tamsamani source
in every dimension. It also proves Corollary 15.2 through the full
image inside all multisimplicial spaces.

### Localization of the simplicial category of presheaf models

Let M be any [theory](WeakUnits/InjectiveTheory.lean) of injectively
fibrant presheaves. Form the simplicial nerve with a discrete space of
objects and the full mapping complexes as homs. In each parameter
degree the arrows are maps X × Δ[k] → Y, composed at the same point of
Δ[k]. [EnrichedFixedArrows](WeakUnits/EnrichedFixedArrows.lean) gives
an isomorphism from each mapping complex to the corresponding arrow fibre.

1. [ModelCotensors](WeakUnits/ModelCotensors.lean) proves closure under
   cotensors by arbitrary simplicial sets. [ParameterCoextension](WeakUnits/ParameterCoextension.lean)
   uses evaluation and constant families to give relative inverse functors
   between the ordinary model category and each parameter category.
2. [VerticalFamilyDiagonal](WeakUnits/VerticalFamilyDiagonal.lean) and
   [EnrichedGridComparison](WeakUnits/EnrichedGridComparison.lean) compare
   the Rezk nerve to the diagonal of the parameterized classifying diagrams.
   The comparison acts on maps into any injectively fibrant test space.
3. [EnrichedMarkedExtension](WeakUnits/EnrichedMarkedExtension.lean)
   extends maps across the weak arrows. [EnrichedInversion](Geometry/Geometry/EnrichedInversion.lean)
   proves that maps from the simplicial nerve to a complete Segal space
   already invert all these arrows, using the horizontal homotopy category.
4. [EnrichedPresentation](Geometry/Geometry/EnrichedPresentation.lean)
   proves the localization universal property for the complete Segal
   reflection of the simplicial nerve. [EnrichedLocalization](Geometry/Geometry/EnrichedLocalization.lean)
   constructs an equivalence with the complete reflection of the Rezk
   nerve that agrees strictly on ordinary arrows. All fixed arrow fibres
   of the two completions are homotopy equivalent.
5. [EnrichedCompletion](WeakUnits/EnrichedCompletion.lean) proves that
   the map from each **original** mapping complex to its completed fibre
   is a simplicial homotopy equivalence. [StrictUnderSpace](WeakUnits/StrictUnderSpace.lean)
   adjusts the inverse comparison relative to the subcomplex of ordinary
   arrows. The resulting map to the localization takes each ordinary
   arrow to its specified image in every parameter degree.

[OriginalMappingSpaces](Geometry/Geometry/OriginalMappingSpaces.lean)
and [PresheafMappingSpaces](Geometry/Geometry/PresheafMappingSpaces.lean)
give the actual maps of Mathlib simplicial sets after a universe lift.
They induce equivalences of fundamental groupoids and homotopy equivalences
on geometric realizations, with isomorphisms on all positive homotopy
groups at every basepoint. [OriginalComponents](Geometry/Geometry/OriginalComponents.lean)
identifies the induced map on π₀ with the word calculation above.

In the opposite direction, [RealizedMappingSpaces](Geometry/Geometry/RealizedMappingSpaces.lean)
computes the localized mapping spaces of both strict sources by the
mapping complexes of their Θ₄ realizations, and those of Tamsamani sets
by their completed grids in each dimension. The map uses a chosen
homotopy inverse. Its triangle with the relative functor commutes by a
single simplicial homotopy. It recovers the formula for ordinary arrows
on components.

### Derived mapping complexes and composition

For any two simplicial presheaves A and B and any of the theories above,
let R be local replacement. [AmbientMappingSpaces](Geometry/Geometry/AmbientMappingSpaces.lean)
gives a simplicial homotopy equivalence from Map(A, RB) to the
mapping space in the localization of **all** presheaves at the maps
tested by local objects. It sends an ordinary f followed by the unit
of B to the specified vertex of the localization. When B is local,
[LocalTargetMappingSpaces](Geometry/Geometry/LocalTargetMappingSpaces.lean)
computes the same fibre by Map(A, B). Neither assertion requires a
fibrancy hypothesis on A.

* [EnrichedReflection](WeakUnits/EnrichedReflection.lean) extends
  the replacement functor to each entire mapping complex, agreeing
  with the functor on every ordinary arrow and commuting with the
  unit. [DerivedExtension](WeakUnits/DerivedExtension.lean) extends
  an arrow A → RB to RA → RB by a simplicial section. Different
  extensions admit a homotopy over the base relative to the original
  complex.
* [DerivedComposition](WeakUnits/DerivedComposition.lean) defines
  composition by extending the second arrow. Both unit laws hold
  strictly. [DerivedAssociator](WeakUnits/DerivedAssociator.lean)
  constructs a simplicial homotopy between the two triple products,
  stationary when any input is a unit. [DerivedWordCalculus](Geometry/Geometry/DerivedWordCalculus.lean)
  proves that the resulting composition on components is the one in
  the ordinary localization. The class of A → RB is represented by
  that arrow followed by the inverse unit of B.
* [BinarySpineSection](WeakUnits/BinarySpineSection.lean) chooses
  composition on the localization by a section of the binary Segal
  map with fixed vertices. [EnrichedTriangles](WeakUnits/EnrichedTriangles.lean)
  constructs triangles with prescribed composite before completion.
  [CompareMappingProducts](Geometry/Geometry/CompareMappingProducts.lean)
  compares both the original and derived products with the chosen
  Segal product by simplicial homotopies on pairs of mapping spaces.
  [RealizedProductComparison](Geometry/Geometry/RealizedProductComparison.lean)
  proves this compatibility for the strict and Tamsamani sources,
  including the comparisons between Θ and grid models.

### Localized morphisms and the boundary tests (§§7–8)

For strict models A and B in dimension four, the comparison starts at
the fixed-endpoint Kan complex of the localization. Each ordinary arrow
is sent to the constant family of its realization, in every degree.
[LocalizedInclusions](WeakUnits/LocalizedInclusions.lean) proves that the
constant families embed. [RelativeInverse](WeakUnits/RelativeInverse.lean)
and [SourceMappingSpaces](Geometry/Geometry/SourceMappingSpaces.lean)
choose the inverse comparison with those exact values.

* [LocalizedLabellings](Geometry/Geometry/LocalizedLabellings.lean)
  compares this complex with the marked positive, pure and rectangular
  complexes. The route through the pure site gives the same simplicial
  map as the direct route. [LabelNaturality](Geometry/Geometry/LabelNaturality.lean)
  proves naturality up to simplicial homotopy separately for precomposition
  and postcomposition by strict arrows.
* [LocalizedBoundaryTest](Geometry/Geometry/LocalizedBoundaryTest.lean)
  detects invertible morphisms of the homotopy category by applying
  Lemma 8.1 to their actual labels. [OriginalBoundaries](Geometry/Geometry/OriginalBoundaries.lean)
  identifies this condition with the Dwyer–Kan test on strict arrows.
  [CoverageForcesMarking](WeakUnits/CoverageForcesMarking.lean) proves
  in any finite dimension that every simplex passing the boundary tests
  preserves the markings, provided the target is complete Segal with
  zero-truncated top fibres.
* [UnmarkedBoundarySpaces](Geometry/Geometry/UnmarkedBoundarySpaces.lean)
  exhibits a pullback of simplicial sets. The full subcomplex of
  equivalences maps to the full subcomplex of all coherent rectangular
  labels passing the tests. Both are Kan complexes. The map between
  them is a simplicial homotopy equivalence and induces isomorphisms on
  all homotopy groups after realization, with the indicated basepoints.
* [ClassifyingBoundaryTests](Geometry/Geometry/ClassifyingBoundaryTests.lean)
  identifies components of the latter complex with isomorphisms between
  the localized objects. Two passing labels give the same isomorphism
  exactly when they belong to the same component of the unrestricted
  labelling complex. [BoundaryIsomorphisms](Geometry/Geometry/BoundaryIsomorphisms.lean)
  also recovers the original localized arrow under this bijection.

### Fixed tuples and change of universe

The discrete object space of the simplicial nerve can be large. For
a small set of labels, [LabelledSpines](WeakUnits/LabelledSpines.lean)
recovers a string from its adjacent arrows and [LabelledFibrancy](WeakUnits/LabelledFibrancy.lean)
checks the fibrations required before injective replacement.
[PreparedReflection](WeakUnits/PreparedReflection.lean) handles this
replacement on strict fibres. Every small family of simplices in the
large nerve uses only a small set of objects. [CompletedSupports](WeakUnits/CompletedSupports.lean)
propagates this bound through completion. [FamilyDescent](WeakUnits/FamilyDescent.lean)
uses the resulting small subobjects to descend a homotopy equivalence,
and [FullCompletionDK](WeakUnits/FullCompletionDK.lean) gives the
Dwyer–Kan conclusion for the large nerve, including every fixed tuple.


[SmallSegalDK](WeakUnits/SmallSegalDK.lean) proves that the unit of
complete Segal reflection is a Dwyer–Kan equivalence for a small
injectively fibrant Segal space. It is surjective on components of the
object space. For every finite tuple of objects the map of strict
fibres has a vertical simplicial homotopy inverse. In particular the
endpoints of arrows stay fixed. The target of this unit is the same
large reflection used in the localization construction.

* [BoundedSegalTests](WeakUnits/BoundedSegalTests.lean) reduces the
  lifting tests to subobjects of quotients of individual representables.
  [SmallClosedModels](WeakUnits/SmallClosedModels.lean) uses terms for
  chosen fillers to construct small complete Segal subobjects.
  [SmallTargetPrinciple](WeakUnits/SmallTargetPrinciple.lean) then
  transfers the universal property to arbitrary target universes.
* [ThetaLineFibrancy](WeakUnits/ThetaLineFibrancy.lean) and
  [ThetaLineSpines](WeakUnits/ThetaLineSpines.lean) identify the cylinder
  and spine tests with injective fibrancy and core restriction on Θ₁.
  [ThetaLineEquivalence](WeakUnits/ThetaLineEquivalence.lean) identifies
  the walking-isomorphism test with saturation and the inverse-triangle
  condition. The proof extends an inverse pair through the horizontal
  Kan core and proves the converse by the two alternating triangles.
* [ThetaLineFixed](WeakUnits/ThetaLineFixed.lean) applies the Θ completion
  theorem to each tuple. [SmallReflectorTransfer](WeakUnits/SmallReflectorTransfer.lean)
  proves independence from the particular complete target satisfying the
  universal property. [SupportedCompletion](WeakUnits/SupportedCompletion.lean)
  applies this to the stages of the large reflector supported on small
  Segal subobjects.

### Complete Θₙ-spaces as Mathlib simplicial presheaves

[SmallInternalHom](Geometry/Geometry/SmallInternalHom.lean) identifies
the function complex with Mathlib’s internal hom, naturally in both
arguments. [SmallWeakMaps](Geometry/Geometry/SmallWeakMaps.lean) tests
weak equivalences by precomposition on these internal homs for every Kan
complex. This is equivalent to homotopy equivalence after functorial Kan
replacement. [InjectiveDiagrams](Geometry/Geometry/InjectiveDiagrams.lean)
uses this test to characterize injective fibrancy by extension along
monomorphisms that are weak equivalences at each object.

For a shape category C, [PresheafFamilies](Geometry/Geometry/PresheafFamilies.lean)
represents maps out of F × K by a simplicial mapping space, Kan when
the target is injectively fibrant. [ThetaDiagrams](Geometry/Geometry/ThetaDiagrams.lean)
expresses completeness and the Segal condition by lifting on these
mapping spaces. [TopFibres](Geometry/Geometry/TopFibres.lean) cuts out
the top fibre as the simplicial subcomplex on which both face maps
are prescribed constants. Its map to the discrete simplicial set of
Mathlib `π₀` classes must lift against all boundary inclusions.
[DiagramsOfModels](Geometry/Geometry/DiagramsOfModels.lean) proves
that the full relative subcategories of Θₙ and iterated diagrams are
isomorphic to the corresponding models in the core library.

* [PresheafRepresentation](Geometry/Geometry/PresheafRepresentation.lean)
  gives the two natural transformations of Theorem 1.1 and proves the
  inverse identities in `π₀` of the presheaf mapping spaces. In every
  dimension it detects the Dwyer–Kan equivalences of the recursive source.
* [PresheafResults](Geometry/Geometry/PresheafResults.lean) compares
  the localizations using these full subcategories and all natural
  transformations. The comparison of Corollary 15.2 factors through
  Θ₄ and the four-fold diagrams. The iterated diagram condition uses
  the recursive row, spine and top hom tests on the product site.

### Reflection from all Θ-presheaves (§13)

The target of Theorem 1.2 can also be presented by localizing the
whole category of Θ₄-presheaves. The construction works for every
finite dimension, with a separate verification in dimension zero.

* [ZeroBoundary](WeakUnits/ZeroBoundary.lean) proves that a Kan complex
  has a trivial fibration to its discrete set of components exactly when
  every boundary of dimension at least two has a filler.
  [FibreBoundaries](WeakUnits/FibreBoundaries.lean) proves the relative
  version for Kan fibrations. [HigherFrames](WeakUnits/HigherFrames.lean)
  proves the corresponding lifting result with simplicial parameters.
* [TopRestriction](WeakUnits/TopRestriction.lean) identifies this
  restriction test with zero-truncation over every parallel pair of
  top faces. [TopGenerators](WeakUnits/TopGenerators.lean) adds the
  pushout products of the top globe boundary with the simplicial
  boundaries in dimensions at least two to the complete Segal tests.
* [TopReflector](WeakUnits/TopReflector.lean) applies the small object
  construction to this family. For every diagram `X`, the unit
  `X → R X` is monic. For every complete truncated target `T`,
  `Map(R X, T) → Map(X, T)` is a trivial fibration.
  [TopDetection](WeakUnits/TopDetection.lean) identifies the maps
  inverted by these tests with the maps that become objectwise homotopy
  equivalences under replacement.
* [TruncatedReflection](Geometry/Geometry/TruncatedReflection.lean)
  gives the functor and natural transformation on Mathlib presheaves.
  [TruncatedLocalization](Geometry/Geometry/TruncatedLocalization.lean)
  identifies the ordinary localization with the category of complete
  truncated objects with morphisms given by `π₀` of the mapping spaces.
  [AmbientComparison](Geometry/Geometry/AmbientComparison.lean) proves
  the two-sided comparison on relative nerves and localization mapping
  spaces, including the composite from strict four-categories.

### Standard multisimplicial diagrams (Proposition 15.1 and Corollary 15.2)

[ProductSimplex](Geometry/Geometry/ProductSimplex.lean) and
[ProductCoordinates](Geometry/Geometry/ProductCoordinates.lean) identify
both recursive indexing categories with the product `Fin n → SimplexCategory`
by isomorphisms of categories, including the empty product.
[GridModels](Geometry/Geometry/GridModels.lean) puts the two full
subcategories inside the functor categories on this common index, with
values in `Type` and `SSet` respectively.

* [GridCompletion](Geometry/Geometry/GridCompletion.lean) constructs the
  discrete inclusion `j`, the recursive completion functor and its unit.
  On complete diagrams the unit is an objectwise weak equivalence.
* [CompletionFactorization](Geometry/Geometry/CompletionFactorization.lean)
  identifies the forward functor `R` after forgetting the model conditions
  with `j` followed by completion. It identifies the reverse functor `D`
  in recursive coordinates with the components of the tuple construction
  evaluated in simplicial degree zero. Both are equalities of functors.
  A map between Tamsamani objects is a Dwyer–Kan equivalence exactly when
  its completed discrete diagram is an objectwise weak equivalence.
* [GridResults](Geometry/Geometry/GridResults.lean) proves the localization
  comparison for these specific functors in every finite dimension.
  Corollary 15.2 uses their composites with the comparison from globular
  objects in dimension four.

### The enriched universal property of recursive completion

For every multisimplicial diagram `F` and every injectively fibrant
complete n-fold Segal space `H`, restriction along the unit induces a
trivial fibration from `Map(completion F, H)` to `Map(F, H)`.
There is no truncation hypothesis on `H`.
[GridMapping](Geometry/Geometry/GridMapping.lean) represents both mapping
objects by pointwise tensors on the ordinary product of simplex categories.
[GridUniversal](Geometry/Geometry/GridUniversal.lean) proves the lifting
property, monicity of the unit and the mapping-space criterion for a
Dwyer–Kan equivalence between set-valued Tamsamani objects.

* [RightMapping](WeakUnits/RightMapping.lean) transports parameterized
  families across right extension. [OuterUniversal](WeakUnits/OuterUniversal.lean)
  applies this to the pushout used to complete the outer direction.
* [EnrichedExtensions](WeakUnits/EnrichedExtensions.lean) and
  [RowExtension](WeakUnits/RowExtension.lean) assemble compatible row
  extensions with prescribed simplicial boundary. The hypothesis tests the
  inclusion at every source row against every target row.
* [TamUniversal](WeakUnits/TamUniversal.lean) proves the restriction theorem
  by induction. [TamMappingTests](WeakUnits/TamMappingTests.lean) and
  [GridDetection](Geometry/Geometry/GridDetection.lean) identify the maps
  detected by all such targets with objectwise weak equivalences after
  completion whenever both completed objects are complete. The latter
  condition is proved for the discrete inclusions of Tamsamani objects.

### Completing arbitrary multisimplicial diagrams (§15)

[GridGenerators](WeakUnits/GridGenerators.lean) constructs small families
of monomorphisms in all dimensions. They present both the complete n-fold
Segal spaces and their full subcategory with 0-truncated top hom spaces.
The induction uses the following tests.

* [FreeRowMapping](WeakUnits/FreeRowMapping.lean) identifies maps from
  a freely generated row with maps into that row. [GlobularGenerators](WeakUnits/GlobularGenerators.lean)
  detects constancy of the zero row by split inclusions.
* [AdjacentOverlap](WeakUnits/AdjacentOverlap.lean) and
  [AdjacentLabels](WeakUnits/AdjacentLabels.lean) glue the consecutive
  edges along their common vertices. [SpineGenerators](WeakUnits/SpineGenerators.lean)
  identifies the resulting restriction with the Segal map, including
  its simplicial parameters.
* [PulledGenerators](WeakUnits/PulledGenerators.lean) transports the
  tests on Θ along the rectangular index. Once the rows are complete
  and satisfy the outer Segal and zero-row tests, the evaluation
  counit is an objectwise equivalence. This detects outer completeness.

[PresentedReflection](WeakUnits/PresentedReflection.lean) applies the
small object construction to any such family.
[GridPresentations](Geometry/Geometry/GridPresentations.lean) transports
both reflections and their monic units to the Mathlib functor category
on the product of simplex categories. [GridLocalizations](Geometry/Geometry/GridLocalizations.lean)
proves `Functor.IsLocalization` there. The comparison functor takes
values in a full subcategory with morphisms given by components of
simplicial mapping spaces.
[PresentedComparison](Geometry/Geometry/PresentedComparison.lean) also
gives the two-sided comparison on the relative categories.

[GlobalTamsamani](Geometry/Geometry/GlobalTamsamani.lean) proves that
the unrestricted completion of a discrete Tamsamani object already
has 0-truncated top hom spaces. It constructs a natural zigzag of
objectwise weak equivalences to the recursive output.
[GlobalComparison](Geometry/Geometry/GlobalComparison.lean) proves
Proposition 15.1 and Corollary 15.2 for this unrestricted functor
composed with `j`. The inverse is the same tuple construction `D`.

**Strict positive labels.** [CylinderExactComparison](Geometry/Geometry/CylinderExactComparison.lean) treats maps from the actual
marked cylinders. For every family, exact classification on the named
hom fibres is equivalent to recursive admissibility together with
pointwise equivalence of the maps. [EnrichedInputLabels](Geometry/Geometry/EnrichedInputLabels.lean) specializes the test to
enrichments and their functors. [ExactCylinderLifts](Geometry/Geometry/ExactCylinderLifts.lean) constructs lifts whose restriction
is equal to the given family and proves that every such lift is a
pointwise equivalence. The point fibres on realized mapping spaces
are contractible by [CylinderLabelFibres](Geometry/Geometry/CylinderLabelFibres.lean). Their product, and the product of the spaces
of homotopies fixed on the entire positive label between two such lifts,
are contractible by [FamilyLabelFibres](Geometry/Geometry/FamilyLabelFibres.lean).

### Recognition from a coherent rectangular labelling (Lemma 8.1)

The single-category statement is
[Rectangular.lemma_8_1](WeakUnits/GlobularRecognition.lean). It takes a
vertex of the two-sided homotopy end on the positive rectangular index,
with no strict lift supplied. It gives the recursive weak-unit structure
and an inducing pointwise equivalence, unique up to homotopy.

* [CoherentCoverage](WeakUnits/CoherentCoverage.lean) reads the labelling
  on globes using the homotopy right Kan extension. Each successive hom
  fixes the two endpoint labels. [PairedLifting](WeakUnits/PairedLifting.lean)
  and [PositiveHomLifting](WeakUnits/PositiveHomLifting.lean) give the
  fibrations used to compute these fibres. Coverage is invariant under
  [pointwise equivalence](WeakUnits/PositiveCoverage.lean) and
  [a path of labellings](WeakUnits/CoveragePaths.lean).
* [CoherentRecognition](WeakUnits/CoherentRecognition.lean) uses rectangular
  density to obtain a strict positive representative and transfers the
  component tests to it. [InducedUniqueness](WeakUnits/InducedUniqueness.lean)
  proves that every inducing map is an equivalence.
* [MovingUnitFaces](WeakUnits/MovingUnitFaces.lean) transports paths to
  degeneracies as the two faces move. Consequently a
  [homotopy commuting square](WeakUnits/CoherentUnitPreservation.lean)
  preserves weak units and induces a natural square up to homotopy.
* [RectangularSpans](WeakUnits/RectangularSpans.lean) inverts a backwards
  objectwise equivalence in the homotopy end. The tests are
  [independent of refinement](WeakUnits/RefiningSpans.lean).
  [SpanRecognition](WeakUnits/SpanRecognition.lean) and
  [SpanSquares](WeakUnits/SpanSquares.lean) give recognition, uniqueness,
  preservation and naturality directly for these spans.

The converse holds as well.
[CanonicalCoverage](WeakUnits/CanonicalCoverage.lean) proves the tests
for the canonical label by induction on the hom comparisons.
[RecognitionConverse](WeakUnits/RecognitionConverse.lean) characterizes
recursive towers by the existence of a covered labelling. Given two
covered labellings, [RecognizedFunctors](WeakUnits/RecognizedFunctors.lean)
characterizes preservation of weak units by the existence of a
compatible map on targets. This map is unique up to homotopy, and
[RecognizedEquivalences](WeakUnits/RecognizedEquivalences.lean)
detects the Dwyer–Kan condition on it.

[BoundaryCoverage](Geometry/Geometry/BoundaryCoverage.lean) reads each
test on the path components of the simultaneous topological fibre of
the two face maps. The recursion ends with a bijection. For dimension
zero it tests the object map alone. These conditions cut out a
[clopen subspace](Geometry/Geometry/RecognitionLocus.lean) of the
realized homotopy end. A point of the subspace determines an inducing
equivalence up to a path of presheaf maps.
[EquivalenceLocus](Geometry/Geometry/EquivalenceLocus.lean) proves the
space-level statement for every recursive source. Evaluation on its
canonical label is a homotopy equivalence from the union of components
of pointwise equivalences onto the space of labellings passing the
tests. It restricts the homotopy inverse and both inverse homotopies
to these subspaces. [GeometricRecognition](Geometry/Geometry/GeometricRecognition.lean)
applies this result to the representative of Theorem 1.1.

### Specialization to the four explicit layers

[FourAsTower](WeakUnits/FourAsTower.lean) keeps the cells, the strict
maps and the positive nerve. [FourIntrinsicMarks](WeakUnits/FourIntrinsicMarks.lean)
identifies the inductively defined markings with the four classes of
identity representatives by computing each successive relation on
adjacent cells. [FourAdmissibility](WeakUnits/FourAdmissibility.lean)
proves equivalence of the recursive predicates and equality of the
realizations. [ReadingFourDisks](WeakUnits/ReadingFourDisks.lean)
recovers a cell with its full boundary from each disk. Thus
[FourUnitMaps](WeakUnits/FourUnitMaps.lean) obtains unit preservation in
both directions. [FourTowerEquivalence](WeakUnits/FourTowerEquivalence.lean)
identifies the two tests for weak equivalence.
[FourLabelRecognition](WeakUnits/FourLabelRecognition.lean) and
[FourLabelSquares](WeakUnits/FourLabelSquares.lean) apply the coherent
criterion to the actual four-layer source and its marked realization.

### Recognition and descent on the pure site

[PureLabelRelations](WeakUnits/PureLabelRelations.lean) identifies the
fibres of all five maps to components. At each prescribed boundary the
maps identify two cells exactly when they are equivalent by the
recursive test. At dimension four this means equality.
[DetectFour](WeakUnits/DetectFour.lean) proves the calculation for the
canonical label. [RecognizeAcrossSpan](WeakUnits/RecognizeAcrossSpan.lean)
transports it between comparisons using pairs of generators lifted
over the same boundary path. [ComparisonPaths](WeakUnits/ComparisonPaths.lean)
also proves invariance of the hypotheses under a homotopy of labellings.

[IntrinsicDescent](WeakUnits/IntrinsicDescent.lean) proves the second
statement in [PresentationChallenge](PresentationChallenge.lean).
Suppose a strict map is surjective on objects and in every fixed
boundary fibre through degree three, and bijective in degree four.
The intrinsic unit conditions hold on one side exactly when they hold
on the other. The map preserves units and, whenever the conditions hold,
is a weak equivalence. [LiftJoints](WeakUnits/LiftJoints.lean) lifts
composable boundaries with the same middle cell, [WeakUnitImages](WeakUnits/WeakUnitImages.lean)
transports the witnesses to both translations, and
[ImageRecursive](WeakUnits/ImageRecursive.lean) descends the tests one
layer at a time. [PureIntrinsic](WeakUnits/PureIntrinsic.lean) applies
this to a pure comparison with an arbitrary strict source. The component
tests already force the existence of recursive weak units.

[PureStrictMapping](WeakUnits/PureStrictMapping.lean) compares the strict
mapping spaces into a full Segal target and its replacement on the pure
site. [ReadingPureLabels](WeakUnits/ReadingPureLabels.lean) lifts a pure
labelling of the native nerve to the positive site up to a path.

[InducingPureMaps](WeakUnits/InducingPureMaps.lean) proves an equivalence
for a prescribed pure label. The five component tests hold exactly when
the strict source has recursive weak units and a pointwise equivalence
from its realization induces the given label. All inducing maps are then
equivalences, and any two are homotopic. [ReadingHoms](WeakUnits/ReadingHoms.lean)
and [TowerFromPure](WeakUnits/TowerFromPure.lean) recover the tests on
the iterated homs from the fixed-boundary fibres.

[PureRows](WeakUnits/PureRows.lean) compares mapping spaces in all
dimensions by restricting a labelling to the rectangular probes.
[MatchesRectangles](WeakUnits/MatchesRectangles.lean) proves that in
dimension four the tests agree for any two labels corresponding under
this comparison. [PureRowSquares](WeakUnits/PureRowSquares.lean) gives the
same equivalence for the commutativity of squares. Thus the criterion in
[SectionNine](WeakUnits/SectionNine.lean) is independent of the choice
of complete presentation and the rectangular representative.

For a natural label on raw four-dimensional cell data,
[PresentedArrows](WeakUnits/PresentedArrows.lean) derives preservation
of units from lifts of the arrows up to homotopy.
[PointwiseOnPure](WeakUnits/PointwiseOnPure.lean) detects weak equivalences
on the pure target alone. [RecoverComparisonDiagram](WeakUnits/RecoverComparisonDiagram.lean)
constructs a homotopy natural equivalence inducing all prescribed labels,
unique up to objectwise homotopy, when a complete diagram is given.
[ComparisonConsequences](WeakUnits/ComparisonConsequences.lean) derives
the relative extension theorem, natural comparison and strict span
directly from the rectangular hypothesis of §9. On every leg of the
span the maps are surjective in degrees zero to three and bijective
on each top fibre.

### The induction on a strict positive representative

[TowerRecognition](WeakUnits/TowerRecognition.lean) starts with an
arbitrary finite globular tower, a complete target with 0-truncated top
fibres, and a map of positive diagrams. `Recognition.Covers` asks for
surjectivity on components over each prescribed lower boundary, and
bijectivity in the last dimension. At dimension zero there is only the
bijection. From these assumptions `Recognition.recognize` derives all
recursive tests of Definition 7.1. `Recognition.realization` constructs
a pointwise homotopy equivalence whose composite with the canonical
labelling is the given map.

* [FixedUnitLabels](WeakUnits/FixedUnitLabels.lean) requires the two
  faces to agree in the source and the path to a degeneracy to fix
  both faces. [FibreMotions](WeakUnits/FibreMotions.lean) proves that
  the path lies in the required hom.
* [FixedUnitProducts](WeakUnits/FixedUnitProducts.lean) composes such
  paths by lifting a pair of columns with both faces prescribed.
  [RecognizedIdentities](WeakUnits/RecognizedIdentities.lean) identifies
  the corresponding cells with precisely the recursively marked units.
  This proves closure under composition without a separate assumption.
* [RecognizedHoms](WeakUnits/RecognizedHoms.lean) recovers the canonical
  comparison on hom objects. [RecognizedMaps](WeakUnits/RecognizedMaps.lean)
  proves preservation of weak units for strictly commuting maps of
  labellings and naturality up to a homotopy relative to the labels.

### Strict labelling and recognition of identity classes (§8)

[RelativeTrack](WeakUnits/RelativeTrack.lean) descends the comparison span
to a strict positive map, fixed where the first projection is an isomorphism.
For the selected model this includes the whole lower skeleton.
[ComparisonFibre](WeakUnits/ComparisonFibre.lean) and
[FibreInverse](WeakUnits/FibreInverse.lean) give a simplicial homotopy
equivalence on every specified top fibre. Restriction to the pure site
and then to rectangles agrees strictly with direct restriction.

* [EdgeCompression](WeakUnits/EdgeCompression.lean) reduces a path
  in a Kan fibre to one edge over the constant base edge.
  [OuterUnivalence](WeakUnits/OuterUnivalence.lean) relates paths in
  the relative object space to arrows admitting inverse triangles up
  to paths over fixed endpoints. [IteratedCompleteness](WeakUnits/IteratedCompleteness.lean)
  imposes the completeness test in each successive family of arrows.
* [SelectedTriangles](WeakUnits/SelectedTriangles.lean) constructs an
  actual binary witness for every top-direction composition of selected
  cells. [TopComparison](WeakUnits/TopComparison.lean) detects equality
  of four-cells by paths with both endpoints fixed.
  [RepresentativeUnits](WeakUnits/RepresentativeUnits.lean) then identifies
  each lower recursive relation with connectedness at fixed boundary.
  In all four degrees, representatives of the identity act as left and
  right units modulo the corresponding relation.
* [PairedProducts](WeakUnits/PairedProducts.lean) propagates a
  deformation to an identity along two adjacent columns. This gives the
  six compatibility tests for inner units under lower products.
* [CompleteHoms](WeakUnits/CompleteHoms.lean) proves that the hom
  presheaf between any two vertices of a complete Segal Θₙ₊₁-space
  is a complete Segal Θₙ-space. Extension at fixed endpoints uses
  [TwoPoints](WeakUnits/SuspendedPresheaf.lean). For completeness,
  [FibreDeformation](WeakUnits/FibreDeformation.lean) restricts a
  deformation over the boundary to a union of fibres.
* [ArrowTriangles](WeakUnits/ArrowTriangles.lean) parameterizes composition
  by a span of hom presheaves. Its input projection is an objectwise
  trivial fibration. For a representative of an identity, each translation
  agrees with the identity through a common span over both endpoints.
  Conversely, idempotence and equivalence of left translation on the
  endomorphism object suffice to recognize its class.
  [LabelledTranslations](WeakUnits/LabelledTranslations.lean) proves
  this criterion for the labels of the selected model at all four levels.
  [RealizedUnits](WeakUnits/RealizedUnits.lean) tests the idempotence
  condition on components of the complete homs. [CompositionAt](WeakUnits/CompositionAt.lean)
  restricts the composition span along an arbitrary pair of input maps.
  [ActualTranslations](WeakUnits/ActualTranslations.lean) proves that
  inserting a weak unit in either slot gives the identity in the homotopy
  category of the whole hom diagram.

### The strict adjoint and the universal comparison (§§7–8)

[MarkedRepresentative](WeakUnits/MarkedRepresentative.lean) marks the
images of all identity representatives in every dimension.
[MarkedIdempotents](WeakUnits/MarkedIdempotents.lean) tests an idempotent
using the component of its image. [RepresentativeAdjoint](WeakUnits/RepresentativeAdjoint.lean)
produces an actual map from the marked extension to the complete target.
Its restriction is exactly the original strict label. Two such maps are
joined by an edge fixing the full positive diagram.

[CompositionSquare](WeakUnits/CompositionSquare.lean) lifts the product
of two hom labels into the span of binary composition. Its output is
the label of their composite as a natural map on all positive shapes.
[RepresentativeHoms](WeakUnits/RepresentativeHoms.lean) applies this to
each layer. [LastHom](WeakUnits/LastHom.lean) identifies the last map
with the equivalence on four-cell fibres.

[LocalAdjunction](WeakUnits/LocalAdjunction.lean) tests a comparison
by mapping into every complete Segal target. The equivalent tests on
positive, pure and rectangular diagrams apply to the specific adjoint
above. [UniversalRepresentative](WeakUnits/UniversalRepresentative.lean)
proves this property for every innermost hom comparison.
[RepresentativePresentation](WeakUnits/RepresentativePresentation.lean)
propagates it to all four levels, including the outermost label.

### Recovering outer units

Let X be any simplicial presheaf on Θₙ₊₁ and T a complete Segal target.
Retain all inner maps and only the strictly increasing outer maps.
Mark the degenerate outer arrows of X. The map from the full mapping
space to the space of restricted maps carrying those marks to the
components of identities in T is a simplicial homotopy equivalence.
This is [outer_unitality](WeakUnits/PaddedEquivalence.lean).

* [UnitRestriction](WeakUnits/UnitRestriction.lean) reduces the result
  to representables, using an extension by homotopy limits with
  component conditions at marked arrows.
* [ExtraFunctor](WeakUnits/ExtraFunctor.lean) adjoins one vertex to
  each block of equal vertices. The two natural inclusions compare
  an arbitrary shape and its compression inside the enlarged shape.
* [SpineMotion](WeakUnits/SpineMotion.lean) transports each edge while
  keeping the path at a joint shared by both adjacent edges. A marked
  edge over a repeated vertex ends at an actual identity.
  [SpineDescent](WeakUnits/SpineDescent.lean) descends the resulting
  family through the ordinal surjection. [SpineRestoration](WeakUnits/SpineRestoration.lean)
  lifts the family and its homotopy through the two Segal maps.

### Adjoining units to an outer semisimplicial diagram

[BlockCofinality](WeakUnits/BlockCofinality.lean) reduces the marked
right extension at a shape to strings of repetitions of its vertices.
[SingleBlocks](WeakUnits/SingleBlocks.lean) reduces the comparison on
fibres to choosing one vertex of each string. [BinaryAnchors](WeakUnits/BinaryAnchors.lean)
uses first and last Segal decompositions and the two triangle maps
recording a short edge and the long edge. Under these conditions,
existence and uniqueness of the marked loop class at each vertex, and
the comparison on fibres, [BlockUnitalization](WeakUnits/BlockUnitalization.lean)
gives an objectwise homotopy equivalence to the restricted unital
extension, with the mapping property against every complete target.
[SegalAnchors](WeakUnits/SegalAnchors.lean) derives the anchor
conditions from the spine maps and left and right translation on
mapping spaces. It assumes marked edges are loops, a unique marked
class over each source component, and preservation and reflection of
the marking under composition with a marked edge.
[ExpandedSplitting](WeakUnits/ExpandedSplitting.lean) identifies all
edge coordinates inside and between repeated blocks.
[ArbitraryEndpoints](WeakUnits/ArbitraryEndpoints.lean) moves each end
of a joining edge by translating along a marked interval.
[WeakUnitBlocks](WeakUnits/WeakUnitBlocks.lean) proves the full fibre
comparison and recovery of the positive diagram.

[AdjoiningUnits](WeakUnits/AdjoiningUnits.lean) unitalizes and completes
a fibrant outer positive diagram satisfying these conditions with a
Segal and complete inner family. It gives a marked labelling that is
essentially surjective and preserves the spaces over any tuple of
objects up to homotopy equivalence. It also proves the universal
mapping property.

[RowCounit](WeakUnits/RowCounit.lean) extends a rectangular diagram with
all inner maps to the positive outer site. The comparison is an isomorphism
on objects and single arrows. For a fibrant rectangular Segal diagram it
is a homotopy equivalence on every rectangle. [PositiveSpineFibration](WeakUnits/PositiveSpineFibration.lean)
proves the lifting property for the union of overlapping columns.
[SegalReplacement](WeakUnits/SegalReplacement.lean) allows objectwise Kan
inputs with a constant discrete row of objects. [InnerRows](WeakUnits/InnerRows.lean)
derives the inner conditions from completeness of the single-arrow row.
[OccupiedSummands](WeakUnits/OccupiedSummands.lean) proves closure under
disjoint unions by constructing a retract of a product, allowing empty
summands.

[GraphTranslation](WeakUnits/GraphTranslation.lean) shows that the
equivalence test for the output of a triangle is independent of the
parametrization of the inputs. [WeakTranslationCriterion](WeakUnits/WeakTranslationCriterion.lean)
derives the marking and translation conditions from one idempotent loop
acting by equivalences at each object. [NamedHoms](WeakUnits/NamedHoms.lean)
compares the hom spaces over the original labels. [RectangularUnitalization](WeakUnits/RectangularUnitalization.lean)
applies the construction to the three triangle faces up to homotopy.
[NativeMarkedTable](WeakUnits/NativeMarkedTable.lean) groups a strict
positive nerve into rows over lists of object names. Each interval
restriction is a map of marked diagrams, by induction on its length.
The resulting realized rows have the Segal property whenever the
inner presentations are stable under products. [RealizedWeakUnits](WeakUnits/RealizedWeakUnits.lean)
evaluates composition by inverting the binary Segal map. A weak unit
has idempotent class and acts by equivalences in both variables.
[WeakUnitRecognition](WeakUnits/WeakUnitRecognition.lean) proves that, once
one exists, the weak units are precisely the elements acting as identities
on all classes. This uses associativity and injectivity of the translations
on components.

[RecursiveLayer](WeakUnits/RecursiveLayer.lean) assumes inner product
stability, binary preservation of inner marks, existence of weak units
and the marking by identity classes. It constructs a complete target
and an essentially surjective label on the positive site.
[RectangularAdjustment](WeakUnits/RectangularAdjustment.lean) makes the
extension agree exactly with the vertex and arrow maps.
[RecursiveHoms](WeakUnits/RecursiveHoms.lean) proves that the realized
hom objects compare by pointwise homotopy equivalences, even after taking
arbitrary small products, and verifies every globe marking.
[RecursiveComparison](WeakUnits/RecursiveComparison.lean) reduces comparison
with the canonical marked realization to product stability of this outer label.
[RecursiveUnitPath](WeakUnits/RecursiveUnitPath.lean) constructs the
required paths from the marked idempotents to the identity loops and
proves product stability by rectangular descent, including arbitrary
small products over different object names.

[TranslationTest](WeakUnits/TranslationTest.lean) states the two translation
tests on the realized spans without choosing an inverse of the binary
Segal map. [NativeCompositionLaw](WeakUnits/NativeCompositionLaw.lean)
compares these spans with composition in the complete target using
natural triangles over every inner shape. [NativeTranslationsReverse](WeakUnits/NativeTranslationsReverse.lean)
deduces the translation tests from the hom comparisons and identity
laws on components. [NativeQuasiCriterion](WeakUnits/NativeQuasiCriterion.lean)
relates the recursive tests to compatibility of all lower products.
[RecursiveSource](WeakUnits/RecursiveSource.lean) proves the four
successive tests starting at the discrete base. It also derives the
outer marking condition at each step from the preceding comparisons.
[RecursiveFunctors](WeakUnits/RecursiveFunctors.lean) identifies
preservation of the resulting weak units with the strict unital map
condition and detects Dwyer–Kan equivalences on the realized homs.

For Segal fibrant diagrams with complete inner directions,
[SegalLocalTest](WeakUnits/SegalLocalTest.lean) characterizes local
equivalences by full faithfulness on fixed hom objects and essential
surjectivity up to invertible arrows.

### Descent along a cover of the object space

For a fibrant Segal diagram X, pull back the vertex maps of X along
a map from a Kan complex meeting every connected component of its
object space. [ObjectDescent](WeakUnits/ObjectDescent.lean) proves that
the projection induces a homotopy equivalence on mapping spaces into
every complete Segal target. In particular the new object space can
be the discrete set of all objects of X.

The [prism argument](WeakUnits/PrismHomotopy.lean) identifies the
two ends of a family of maps with a separate binary choice at each
vertex. It gives a contraction on every row of the
[Čech diagram](WeakUnits/CechContraction.lean). For a surjective
Kan fibration, [coherent lifts](WeakUnits/CechAnchors.lean) indexed
by a parameter vertex contract the diagonal over X. The
[mapping path factorization](WeakUnits/ObjectPullback.lean) removes
the fibration assumption. The version for the chosen labels is used in
[GridStep](WeakUnits/GridStep.lean) in each positive dimension.

### Iterating the homotopy end

[EndFubini](WeakUnits/EndFubini.lean) gives an isomorphism of simplicial
sets between the homotopy end on a product of small categories and the
iterated homotopy end. The two strings can have different lengths.
Reindexing the first along the second parameter and transporting its
endpoints gives the inverse to diagonal evaluation.

[RowComparison](WeakUnits/RowComparison.lean) applies this to the product
of the injective simplex category and a wide subcategory. Suppose
restriction followed by precomposition identifies the derived mapping
space for each source row and each target row with a union of components.
For an objectwise Kan target this remains true on the product. A coherent
map belongs to that union exactly when its restriction to each individual
row passes the corresponding component test.

### Reduction to lower dimensional presentations

[CompleteTransfer](WeakUnits/CompleteTransfer.lean) transfers relative
completeness along a pointwise equivalence between relative Segal
diagrams. A three-simplex with both long diagonals in the identity
components detects invertibility of its middle edge by
[two out of six](WeakUnits/TwoOfSix.lean).
[SegalTransfer](WeakUnits/SegalTransfer.lean) obtains the Segal
condition for an injective replacement by comparing the spaces of
composable strings over varying endpoints.

[CompleteProducts](WeakUnits/CompleteProducts.lean) proves completeness
of products of relative families over a common base. It includes the
empty product. Applied to the spine of each horizontal row of a complete
Θ diagram, it gives a [pointwise replacement](WeakUnits/CompleteRows.lean)
of the row by a complete Segal diagram in one fewer dimension. The
[marking test](WeakUnits/ProductMarking.lean) can be checked on every
projection separately.

[Row.from_rows](WeakUnits/RowDecomposition.lean) proves a marked
universal property from a local comparison covering the outer units and
a presentation of each row. On the positive side the row can be
replaced by an objectwise equivalent source whose marked cells have
marked columns. On the full side it suffices to have an objectwise
equivalence from the row into the lower dimensional target.
[DiscreteRepresentative](WeakUnits/DiscreteRepresentative.lean) proves
coverage of the outer units for the chosen four-dimensional model.
[GridAssembly](WeakUnits/GridAssembly.lean) and [GridEquivalence](WeakUnits/GridEquivalence.lean)
index the rows by strings of objects and their columns by pairs of consecutive
vertices. [TaggedLifting](WeakUnits/TaggedLifting.lean) gives the lifting
test on the chosen fibres. [GridDecomposition](WeakUnits/GridDecomposition.lean)
then applies the lower dimensional universal properties to products
and disjoint unions. The inductive hypothesis includes arbitrary products
of homs from the same family, including the empty product.

### The representation theorem in the marked model

[RepresentativePresentation](WeakUnits/RepresentativePresentation.lean)
starts with the discrete four-cell fibres and proves the marked mapping
property successively in dimensions 1, 2, 3 and 4. It uses the actual
choice of objects in each hom. [RealizedHoms](WeakUnits/RealizedHoms.lean)
identifies each recursively realized hom and every product of these homs
with the corresponding complete diagram, by a pointwise homotopy
equivalence extending its labels. Such extensions are unique up to a
homotopy fixing the labels.

[RealizedSpan](WeakUnits/RealizedSpan.lean) relates the induced map on
canonical realizations to the span giving composition. It proves existence
and uniqueness of its homotopy class on the complete targets.
[RepresentativeProducts](WeakUnits/RepresentativeProducts.lean) applies
this to each composition and proves that every lower product preserves
weak units. [RimEquivalence](WeakUnits/RimEquivalence.lean) transports
0-truncation over each specified pair of three-cells using
[equivalences on strict Kan fibres](WeakUnits/EquivalenceOnFibres.lean).

The library entry point is
`Rewriting.Construction.Representative.representation` in
[Representation](WeakUnits/Representation.lean). Its only hypothesis
is `W₄ X`. Its conclusion includes the homotopy inverse in the full
diagram category, the strict equality on labels and the mapping
property quantified over all complete targets. The marked extension
and complete replacement are constructed in Lean. The proof avoids
an appeal to a general unitalization theorem. This entry point is
checked with the library. The independent Kan statement file also
checks the fibre theorem used here.

### Realization in arbitrary finite dimension

[FiniteTower](WeakUnits/FiniteTower.lean) defines a tower of layers over
a boundary signature. The root `Globular n` has exactly n directions.
The same construction works over the boundary of any family of homs.
At zero remaining directions its nerve is constant. At a successor it
takes strings labelled in the lower nerves, including the empty strings.
[FiniteTowerMaps](WeakUnits/FiniteTowerMaps.lean) and
[FiniteTowerLaws](WeakUnits/FiniteTowerLaws.lean) prove the strict
map laws and functoriality at all shapes.

[FiniteTowerMarks](WeakUnits/FiniteTowerMarks.lean) marks the identity
classes determined by the preceding realization. No choice of units enters
the object. [FiniteTowerRecursion](WeakUnits/FiniteTowerRecursion.lean)
tests existence by idempotence and the two translations and requires
composition to preserve the inner marks. Induction gives the canonical
hom comparisons, compatibility with finite products of labelled homs,
and 0-truncation over all top boundaries.
[FinitePreservation](WeakUnits/FinitePreservation.lean) proves that the
maps preserving this marking are precisely those preserving weak units
at each boundary. [FiniteTowerCodes](WeakUnits/FiniteTowerCodes.lean)
encodes them by nested pairs of functions to obtain small hom sets.

[FiniteTowerDK](WeakUnits/FiniteTowerDK.lean) proves both the one-step
hom test and the iterated criterion with bijections in top dimension.
[FiniteRealization](WeakUnits/FiniteRealization.lean) constructs the
relative functor to complete Θₙ-spaces with truncated top homs, proves
naturality of the labels, and reflects weak equivalences.
[FiniteMapping](WeakUnits/FiniteMapping.lean) gives the two derived
mapping equivalences and their factorization through the pure site.

### The positive nerve of a nonunital four-category

[NativeSystem](WeakUnits/NativeSystem.lean) starts with an arbitrary
strict globular four-category without specified units. For each shape
it builds a string of objects with one diagram per column, keeping the
lower products. A positive map reads nonempty intervals in the strings.
[NativeFunctoriality](WeakUnits/NativeFunctoriality.lean) proves the
substitution law for these operations. [NativeRealization](WeakUnits/NativeRealization.lean)
marks the four unit images and completes this diagram functorially.

[EssentialImage](WeakUnits/EssentialImage.lean) proves that the original
objects meet every component of the realized object space for **any**
marking on a positive diagram of positive dimension.
[NativeHomComparison](WeakUnits/NativeHomComparison.lean) constructs
the map from the realization of each marked hom to the corresponding
strict hom of the realization. [NativeHomNaturality](WeakUnits/NativeHomNaturality.lean)
proves naturality up to a homotopy fixing the positive labels.

The hypothesis `HomComparison U` in [NativeHoms](WeakUnits/NativeHoms.lean)
requires these maps to be pointwise equivalences at all four levels.
Under that hypothesis [NativeRecognition](WeakUnits/NativeRecognition.lean)
identifies classes of units by their translations. [NativeTruncated](WeakUnits/NativeTruncated.lean)
proves 0-truncation of all top fibres, using [DenseRim](WeakUnits/DenseRim.lean)
to pass from the labelled endpoints to every pair. [NativeEquivalence](WeakUnits/NativeEquivalence.lean)
proves that a unital strict map between coherent such objects realizes
to an equivalence exactly when it passes the recursive algebraic test.

[NativeRepresentative](WeakUnits/NativeRepresentative.lean) establishes
`HomComparison` for the actual selected representatives. The proof
identifies the full positive diagram with the selected grids at each
level and checks the markings and the comparison square on every
suspended shape. It applies to all unital strict maps between these
objects, including maps that do not respect their chosen generators.
For general recursive sources, the separate induction in
[RecursiveSource](WeakUnits/RecursiveSource.lean) derives the same
comparisons. Conversely, coherence together with the comparisons
implies the recursive tests, so the selected representatives pass them.

### Bisimplicial diagonals and products with outer simplices

[HornCriterion](WeakUnits/HornCriterion.lean) identifies the vertical
lifting condition with ordinary horn filling for objects and for maps to
a Kan base. [DiagonalTest](WeakUnits/DiagonalTest.lean) transfers a lifting
problem from a horizontal row to the diagonal. It works for any simplicial
subset of a simplex. The proof assigns a common face to a pair of
simplices and checks independence of the retraction used to read labels.
The vertical sections contract to a vertex of the horizontal simplex.
[DiagonalKan](WeakUnits/DiagonalKan.lean) obtains the Kan and trivial
fibration criteria. [FibreLifting](WeakUnits/FibreLifting.lean) tests a
fibration over a second fibration on the individual vertex fibres.

[GridSegal](WeakUnits/GridSegal.lean) proves that taking a product with
any wreath representable preserves the Segal comparison for a cut in an
outer simplex. A filtration by monotone lattice paths attaches padded
representables. [StaircaseRank](WeakUnits/StaircaseRank.lean) identifies
their intersections with the previous stage by the turns missed by a
simplex. [StaircaseFaces](WeakUnits/StaircaseFaces.lean) proves the
required extension property after deleting any collection of faces
that leaves each spatial vertex and a vertex on the time cut.
[GridHorns](WeakUnits/GridHorns.lean) treats products with inner horns.

[TimeAdjunction](WeakUnits/TimeAdjunction.lean) constructs the associated
bisimplicial mapping objects. Restricting a representable to its vertices
is an injective fibration in the vertical direction and lifts every inner
horn in every horizontal row by [TimeVertices](WeakUnits/TimeVertices.lean).
### Transport along equivalences

[WhiskeringEquivalence](WeakUnits/WhiskeringEquivalence.lean) proves that
composition with an invertible arrow on either side acts by a homotopy
equivalence on each shape of a hom diagram. The proof constructs
associativity and inverse homotopies for arbitrary simplicial families.
[QualifiedFibres](WeakUnits/QualifiedFibres.lean) tests extension over
prescribed vertices. It allows the outer triangle argument to hold
the invertible edge and its opposite vertex fixed.

[SquareTiles](WeakUnits/SquareTiles.lean) glues two triangles to
transport a label from either end of an interval.
[SpatialTransport](WeakUnits/SpatialTransport.lean) applies spatial
Segal cuts to transport the labels of any wreath representable.
[AllTimeHorns](WeakUnits/AllTimeHorns.lean) then fills all time horns
relative to the columns of equivalences at the spatial vertices.
[CoreHorns](WeakUnits/CoreHorns.lean) treats time horns at a single
vertex in dimensions at least two. [MarkedRows](WeakUnits/MarkedRows.lean)
uses two-out-of-three to show that all the edges of the filler are
invertible.

[TravelDiagonal](WeakUnits/TravelDiagonal.lean) constructs a natural
map to the diagonal of the diagram of labels with invertible time
edges. For a Segal fibrant input each resulting space is Kan and
projects by a Kan fibration to the moving list of vertices. [TravelComparison](WeakUnits/TravelComparison.lean)
proves that the initial-time map relative to these vertices is a trivial
fibration. The horizontal contraction in [ConstantLatching](WeakUnits/ConstantLatching.lean)
respects degeneracies. It identifies the zero column with the diagonal
on each fibre. [DiagonalDescentTest](WeakUnits/DiagonalDescentTest.lean)
proves the mapping-space version for any bisimplicial set whose initial
evaluations are trivial fibrations.

### Completing the outer direction

[TravelFixed](WeakUnits/TravelFixed.lean) identifies the fibres with the
original spaces of diagrams having prescribed vertices.
[FixedSpines](WeakUnits/FixedSpines.lean) proves that an injectively
fibrant target of a fixed-vertex equivalence is Segal if the source is
Segal fibrant and the map meets every component of the target object
space. [TravelSegal](WeakUnits/TravelSegal.lean) applies this to an
injective replacement of the diagonal.

[FaithfulInverses](WeakUnits/FaithfulInverses.lean) proves reflection
of invertibility under a fully faithful map.
[BendContraction](WeakUnits/BendContraction.lean) contracts a marked
arrow toward its source by taking the minimum of the spatial coordinate
and a time parameter. [OuterCompletion](WeakUnits/OuterCompletion.lean)
deduces completeness in the outer direction.
[CompletenessDescent](WeakUnits/CompletenessDescent.lean) descends
iterated completeness through objectwise surjective Kan fibrations
with cartesian naturality squares. Applied after suspension, this proves
[LowerCompleteness](WeakUnits/LowerCompleteness.lean).

For a Segal fibrant diagram on Θₙ₊₁ complete in the inner n directions,
[InnerSegalCompletion](WeakUnits/InnerSegalCompletion.lean) proves that
the diagonal replacement is complete. Naturality of the reflector then
shows that its unit preserves the spaces of diagrams with prescribed
vertices and meets every component of the completed object space.
For the recursive towers, [RecursiveLayer](WeakUnits/RecursiveLayer.lean)
supplies the step from the positive input and its chosen inner models.
The adjacent realizations are compared by
[IndependentLayerHoms](WeakUnits/IndependentLayerHoms.lean).

### Functorial attachment

[FreeFillers](WeakUnits/FreeFillers.lean) works on any of the small
indexing categories with a chosen terminal object. Given a small family
of monomorphisms, it constructs a functor with a natural inclusion and
natural fillers for all generating extension problems. A new simplex
is a [tree](WeakUnits/CellTrees.lean) recording the entire attaching map
and a simplex outside the attaching subobject. Restriction to the
attaching subobject returns the corresponding subtree.

[TreeLifting](WeakUnits/TreeLifting.lean) proves the left lifting property
of the inclusion against every map lifting against the generators.
[CotensorSquare](WeakUnits/CotensorSquare.lean) deduces a trivial fibration
of mapping spaces from the corresponding hypothesis on each generator.

### Model categories of simplicial presheaves

[PresheafModelStructure](Geometry/Geometry/PresheafModelStructure.lean)
constructs a Mathlib `ModelCategory` on the entire presheaf category
for each family of tests specified by a `Presented` structure.
Cofibrations are monomorphisms. The weak equivalences are detected
by the mapping complexes into all models. Both factorizations are
functorial. [PresheafFibrantObjects](Geometry/Geometry/PresheafFibrantObjects.lean)
identifies the fibrant objects with the given models. Every presheaf is
cofibrant, and between fibrant objects weak equivalence is pointwise.

* [MonomorphismTests](WeakUnits/MonomorphismTests.lean) reduces lifting
  against all monomorphisms to the subobjects of quotients of a single
  generator. The proof extends a maximal partial diagonal one simplex
  at a time, retaining every coincidence among its restrictions.
* [LocalSolutionSet](WeakUnits/LocalSolutionSet.lean) factors every square
  from a fixed map to a local equivalence through a small family of
  squares. The bound depends on the fixed map and the presenting tests.
  The proof closes the two subobjects under the chosen pointwise inverse
  and the runs of both homotopies on free cell trees. It also closes them
  under taking branches, so that the trees on each subobject are exactly
  the trees supported there.
* [SmallFactorizations](Geometry/Geometry/SmallFactorizations.lean)
  applies Mathlib's small object argument at a common regular cardinal.
  [SolutionBoxes](Geometry/Geometry/SolutionBoxes.lean) replaces the
  solution squares by weak monomorphisms using a pushout followed by the
  first factorization. [LocalLiftingClass](Geometry/Geometry/LocalLiftingClass.lean)
  proves closure by lifting against cotensor maps.
* [ModelPresentations](Geometry/Geometry/ModelPresentations.lean)
  specializes the construction to injective, Segal, complete and
  top-truncated models. The [three attachment maps](Geometry/Geometry/PastingModelCategory.lean)
  are trivial cofibrations in each of the last three structures, for
  every choice of pushout. [FreeAttachmentModels](Geometry/Geometry/FreeAttachmentModels.lean)
  gives the same test for any free solution with the prescribed faces.
* [ModelRepresentation](Geometry/Geometry/ModelRepresentation.lean)
  gives the comparison in both directions for a fibrant object.
  Every presheaf admits a weak equivalence to the completed cylinder
  of a strict representative in the top-truncated structure on Θ₄.
  [ModelLocalization](Geometry/Geometry/ModelLocalization.lean)
  proves Theorem 1.2 with this entire model category as target and
  identifies the marked arrows with its weak equivalences.

### Diagonal comparison of the complete models (§§7 and 15)

[MixedAxes](WeakUnits/MixedAxes.lean) uses the intermediate sites
Δʳ × Θₙ of [Bergner and Rezk, §7](https://arxiv.org/pdf/1406.4182v3#page=18).
The fibrant objects are injectively fibrant. At a simplex direction
they satisfy the Segal conditions, essential constancy of row zero,
completeness at the inner terminal object and the recursive condition
on all rows. [MixedGenerators](WeakUnits/MixedGenerators.lean) constructs
a small family of tests defining the model structure at each step.

The diagonal sends a pair `([m], c)` to the string of m copies of c.
[MixedExtension](WeakUnits/MixedExtension.lean) proves that right Kan
extension sends complete objects to complete objects. Its evaluation
is a pointwise homotopy equivalence. The enriched adjunction then tests
local equivalences on arbitrary input maps.
[DiagonalRoute](WeakUnits/DiagonalRoute.lean) identifies the composite
of n successive diagonals with `rho n`, including its action on maps.

[QuillenComparison](Geometry/Geometry/QuillenComparison.lean) states the
two lifting conditions and the adjoint map test in terms of the
Mathlib model structures. [MixedModelStructures](Geometry/Geometry/MixedModelStructures.lean)
proves them for every link of this chain.
[RectangularQuillenTheorem](Geometry/Geometry/RectangularQuillenTheorem.lean)
uses the actual restriction and Mathlib's right Kan extension on the
product of simplex categories. The same adjunction is a Quillen
equivalence both on complete objects and after imposing 0-truncation
on the top homs. Restriction preserves and reflects weak equivalences
on the entire presheaf categories.

### The two functors of Corollary 15.2 on all diagrams

[DirectRestriction](Geometry/Geometry/DirectRestriction.lean) uses
restriction on presheaves and Mathlib's right Kan extension on a
fibrant replacement of a grid. Both functors detect weak equivalences.
The transpose of the replacement map and the counit give
[natural comparisons](Geometry/Geometry/DirectUnit.lean) on both entire
categories. [DirectModelComparison](Geometry/Geometry/DirectModelComparison.lean)
localizes this pair with and without the top truncation.

In [DirectGridCorollary](Geometry/Geometry/DirectGridCorollary.lean) one can
therefore pass from the cylinder realization of a strict four-dimensional
object to a multisimplicial set by diagonal restriction, replacement
and the tuple construction. In the reverse direction one starts with
the discrete inclusion and uses the derived right Kan extension.
The [forward zigzag](Geometry/Geometry/DirectZigzag.lean) compares the
restriction after replacement with rowwise fibrant replacement. It
also determines a comparison of the two inverse functors. The
[boundary tests](Geometry/Geometry/DirectCellDetection.lean) then
apply directly to the diagonal of any map of Θ-presheaves and, in
particular, to the diagonal of the cylinder realization of a strict map.

### Truncation at intermediate sites (§§7 and 15)

[MixedHomClosure](WeakUnits/MixedHomClosure.lean) takes the fibre over
a specified pair of vertices and proves the complete conditions in
the remaining directions. The top condition is imposed on those
fibres. On reaching Θₙ it is the condition on Θ-globes.
[MixedTopTransfer](WeakUnits/MixedTopTransfer.lean) proves its invariance
in both directions, one diagonal at a time. The proof transports the
endpoints and uses essential surjectivity to cover arbitrary endpoints
after replacement. [MixedPaths](WeakUnits/MixedPaths.lean) and
[TruncatedMixedModels](Geometry/Geometry/TruncatedMixedModels.lean)
exhibit the same chain of Quillen equivalences for the two choices
of truncation.

At each step the row and the vertex product are fibrant in the inner
complete model. [MixedTupleModel](Geometry/Geometry/MixedTupleModel.lean)
proves that evaluation at the vertices is a fibration there.
The fibres over a tuple, both strict and derived, inherit the top
condition of the outer object. [MixedDerivedTuples](Geometry/Geometry/MixedDerivedTuples.lean)
identifies the resulting map to the product of consecutive homs.
It is a pointwise equivalence and its homotopy class is the unique
one restricting to the Segal map from the strict fibre.

### Grid model structures and the discrete inclusion (§15)

[MultisimplicialModel](Geometry/Geometry/MultisimplicialModel.lean)
transports the model structures to the Mathlib functor category on a
finite product of simplex categories. [GridModelTests](Geometry/Geometry/GridModelTests.lean)
identifies the injective weak equivalences and the fibrant objects of
the two localizations. [DiscreteReplacements](Geometry/Geometry/DiscreteReplacements.lean)
proves that the same unit on a discrete Tamsamani input is a trivial
cofibration with fibrant target in both localizations. The two weak
equivalence tests on these inputs both recover recursive equivalence.

[GridModelResults](Geometry/Geometry/GridModelResults.lean) compares
the localization of the discrete source with the entire truncated model
category and with the full image in complete grids. The functor into
the model category is the discrete inclusion itself. Its
[inverse](Geometry/Geometry/GridFibrantSection.lean) first takes a
fibrant replacement, then discretizes along the specified tuples.
[ThetaGridModels](Geometry/Geometry/ThetaGridModels.lean) gives inverse
relative functors after localization between the two full presheaf
models. [GridModelCorollary](Geometry/Geometry/GridModelCorollary.lean)
composes this pair with the cylinder functor and the grid comparison
in dimension four. The resulting comparison holds for the concrete
localizations, for independent choices and for ordinary localization.

### Derived tuple fibres (Proposition 15.1)

[InnerVertexProduct](Geometry/Geometry/InnerVertexProduct.lean)
proves that restriction from the m-th outer row to the product of its
m+1 vertices is a fibration for the inner injective model structure.
[InnerTupleSquare](Geometry/Geometry/InnerTupleSquare.lean) identifies
the strict fixed tuple of the discretization with the pullback over
the constant sections of these vertices.

To compute the homotopy fibre one can replace the point by a weakly
equivalent object fibred over that product. [DerivedTupleFibre](Geometry/Geometry/DerivedTupleFibre.lean)
constructs the comparison over the row for every such factorization
and every choice of pullback. Its proof uses a [relative cylinder](Geometry/Geometry/RelativeFold.lean)
and Mathlib's fibrant Brown factorization to prove [base change](Geometry/Geometry/FibrantPullback.lean)
of weak equivalences between fibrant objects. The general argument
requires every monomorphism to be a cofibration.
[DerivedTupleTheorem](Geometry/Geometry/DerivedTupleTheorem.lean)
then shows that the strict fibre, a functorially resolved fibre and the
product of consecutive hom objects are complete and top-truncated
in the inner directions. Both comparisons have inverses up to paths
of natural transformations. These statements include m = 0.

[TupleIndexCategory](Geometry/Geometry/TupleIndexCategory.lean)
allows the diagram, the row and the tuple to vary at once. A morphism
includes any monotone map of ordinals, including repetitions and skipped
vertices. The [strict](Geometry/Geometry/TupleStrictFunctor.lean) and
[resolved](Geometry/Geometry/TupleResolvedFunctor.lean) fibres are
honest functors on this category. The [natural comparison](Geometry/Geometry/TupleNaturalComparison.lean)
is an objectwise equivalence at every injectively fibrant input.
[NaturalDerivedTuples](Geometry/Geometry/NaturalDerivedTuples.lean)
identifies the action on the strict fibre with the action on the named
tuple of the Tamsamani discretization, for any row length. It also
compares both actions with the derived one. The formulas respect the
actual images of the vertices under maps of inputs.

### Change of tuples along paths (§15)

[TupleRowsWeak](Geometry/Geometry/TupleRowsWeak.lean) tests the map of
fibres of an injectively fibrant diagram using just rows 0 and m.
For a map between two such diagrams, suppose the images of the source
labels and the prescribed target labels lie in the same components.
[VaryingTupleTransport](Geometry/Geometry/VaryingTupleTransport.lean)
constructs equivalences on both the strict and the derived fibres.
The square of comparisons commutes up to homotopy, as does the square
of projections to row m. The transport depends on paths between labels.
The theorem asserts existence and makes no assertion of independence
from a choice of path.

The proof passes through a pullback over the simplicial interval.
[TransportByComponents](Geometry/Geometry/TransportByComponents.lean)
works for any two maps in the same component of the mapping space
from a fibrant parameter into a fibrant base. The pullbacks of an
injective fibration along those maps admit a homotopy equivalence over
the base up to homotopy. [TupleObjectPaths](Geometry/Geometry/TupleObjectPaths.lean)
assembles the paths of all coordinates into a path of tuple sections.

### Detecting equivalences by fixed boundaries (§15)

[SimplexFibreCriterion](Geometry/Geometry/SimplexFibreCriterion.lean)
tests an acyclic Kan fibration on all its vertex fibres. Pulling back
to a simplex reduces to the initial vertex by right properness.
A boundary lifting problem can then be solved over that simplex.
[TotalFibreTest](Geometry/Geometry/TotalFibreTest.lean) proves that for
a map of Kan fibrations over a weak equivalence, the total map is a
weak equivalence exactly when all induced vertex fibre maps are.
Neither base needs to be Kan.

[EveryTupleVertex](Geometry/Geometry/EveryTupleVertex.lean) identifies
each vertex of the product of object spaces with a tuple taken at the
inner zero index. Degeneracies give a weak equivalence from this
product to the vertex product evaluated at any inner index.
[RowEquivalenceTest](Geometry/Geometry/RowEquivalenceTest.lean) uses
this to recover equivalence of an outer row from the strict or derived
fibres over those tuples, given equivalence on row zero.

For complete grids the test reduces to surjectivity on components of
objects and equivalence on the derived homs of each ordered pair.
With top truncation, [RecursiveBoundaryCriterion](Geometry/Geometry/RecursiveBoundaryCriterion.lean)
iterates this rule until the test is bijectivity of a map of sets.
Both recursions use Mathlib's `SSet.mapπ₀`.
[ModelBoundaryTest](Geometry/Geometry/ModelBoundaryTest.lean) applies
the test after fibrant replacement of an arbitrary map in the
truncated grid model. [AllBoundaryReplacements](Geometry/Geometry/AllBoundaryReplacements.lean)
permits any fibrant completions of the discrete images of Tamsamani
objects and any comparison making the square commute.
[CellBoundaryTest](Geometry/Geometry/CellBoundaryTest.lean) identifies
the same condition with the recursive Dwyer–Kan test on strict cells
in both directions of Corollary 15.2.

### Properness and fibre comparisons

[PullbackHorn](WeakUnits/PullbackHorn.lean) lifts two stages of a
contraction to show that the pullback of a horn along a Kan fibration
is anodyne. [DependentFibration](WeakUnits/DependentFibration.lean)
and [FrobeniusLifting](WeakUnits/FrobeniusLifting.lean) use dependent
products to pass from horns to all anodyne extensions.
[HornBaseChange](Geometry/Geometry/HornBaseChange.lean) proves this for
Mathlib pullbacks and [KanRightProper](Geometry/Geometry/KanRightProper.lean)
deduces right properness over arbitrary simplicial sets.

[PresheafProperness](Geometry/Geometry/PresheafProperness.lean) proves left
properness for every presented model. The injective model is also right
proper. For any presented model the pullback of an objectwise weak
equivalence along a model fibration is an objectwise weak equivalence.
[ProperPullbackCube](Geometry/Geometry/ProperPullbackCube.lean) allows
all three objects of a cospan to vary by weak equivalences if the
same leg of each cospan is a fibration in a right proper model.
[PointwiseCube](Geometry/Geometry/PointwiseCube.lean) applies the result
at each object of the site. [BrownProducts](Geometry/Geometry/BrownProducts.lean)
uses Mathlib's Brown factorization to treat products of weak equivalences
between fibrant objects.

### A model structure on the parameter spaces

[SingleSite](Geometry/Geometry/SingleSite.lean) identifies simplicial
sets with diagrams on the terminal site. [SmallSpaceModel](Geometry/Geometry/SmallSpaceModel.lean)
transports the injective structure across that equivalence.
Cofibrations are monomorphisms. A weak equivalence induces a homotopy
equivalence of function complexes into every Kan complex.
[SmallSpaceFibrations](Geometry/Geometry/SmallSpaceFibrations.lean)
identifies the fibrant objects with Mathlib Kan complexes.
[HornComparison](Geometry/Geometry/HornComparison.lean) proves the
boundary lifting test for trivial fibrations.

[ArbitraryHornCriterion](WeakUnits/ArbitraryHornCriterion.lean) proves
that the lifting condition against all horns suffices over **every**
base. We record a family by labelling each simplex and all its
restrictions. The [classifier](WeakUnits/FamilyCodes.lean) of these
families has a [universal projection](WeakUnits/UniversalHornFamily.lean)
with horn lifting. A [bounded set of labels](WeakUnits/BoundedLabels.lean)
suffices because gluing records only a simplex and data indexed by
operators into it.

To fill a horn in the classifier we first extend the constant family
at its apex. We then follow the two contractions of the horn, using
[extension along a homotopy](WeakUnits/ExtendAlongHomotopy.lean).
The argument uses the fibration extension method of
[Gambino, Sattler and Szumiło, §4.2](https://doi.org/10.1093/qmath/haab057).
Here the path space gives a span of two trivial fibrations.
[FibreSpanCorrection](WeakUnits/FibreSpanCorrection.lean) supplies a
homotopy fixed on the prescribed data. [GluedFibrations](WeakUnits/GluedFibrations.lean)
uses it to fill a horn after gluing, and
[StrictFibreExtension](WeakUnits/StrictFibreExtension.lean) restores
the original labels literally. Thus the classifier is Kan. Pullback
of its universal projection proves the general criterion.

[KanQuillenModel](Geometry/Geometry/KanQuillenModel.lean) now uses
Mathlib's own cofibrations and horn fibrations. The weak equivalences
are the maps passing the Kan mapping test. [KanQuillenTests](Geometry/Geometry/KanQuillenTests.lean)
identifies the acyclic cofibrations with Mathlib anodyne extensions
and the acyclic fibrations with maps lifting against all boundaries.
[KanQuillenProduct](Geometry/Geometry/KanQuillenProduct.lean) and
[KanQuillenEnrichment](Geometry/Geometry/KanQuillenEnrichment.lean)
give the cartesian and simplicial axioms with these classes.
[PastingContinuousLifts](Geometry/Geometry/PastingContinuousLifts.lean)
applies them to Theorem 1.3. The realized map of relative mapping
spaces has a continuous section and a fibrewise contraction fixed
on the section. The compact-open space of lifts of every continuous
family is contractible. [FreeContinuousLifts](Geometry/Geometry/FreeContinuousLifts.lean)
allows arbitrary choices of the free solution and the pushout.

[SpaceProduct](Geometry/Geometry/SpaceProduct.lean) proves the cartesian
pushout product axiom for arbitrary choices of the pushout.
[TwoModelLifting](Geometry/Geometry/TwoModelLifting.lean) states both
simplicial lifting axioms for presheaves using actual model structures
on the presheaves and on the simplicial parameters.

### Simplicial lifting and relative attachment maps

[ModelPushoutProduct](Geometry/Geometry/ModelPushoutProduct.lean)
proves the pushout product axiom for a presheaf cofibration and a
monomorphism of simplicial sets. The result holds for any choice of
pushout. A weak equivalence in either input gives a trivial cofibration.
The [enriched lifting axiom](Geometry/Geometry/SimplicialModelLifts.lean)
uses the actual map

```
Map(B,X) → Map(A,X) ×_{Map(A,Y)} Map(B,Y).
```

For a cofibration A → B and a fibration X → Y this is a Mathlib
Kan fibration. It lifts against every monomorphism of simplicial sets
if either input is also a weak equivalence. The proof identifies
[the lifting problems](Geometry/Geometry/CornerAdjunction.lean)
using the tensor in simplicial presheaves. The weak equivalences of
simplicial sets are detected by mapping into Kan complexes.
[EnrichedPastingModel](Geometry/Geometry/EnrichedPastingModel.lean)
applies this to each free attachment of Theorem 1.3 in all three
localized structures. The target of the fibration can vary.

### The natural section on fibrant objects (Lemma 13.1)

[ReplacementWithSections](Geometry/Geometry/ReplacementWithSections.lean)
constructs a functorial fibrant replacement with chosen extensions
for any small family of trivial cofibrations in one of these models.
Each restriction on Hom sets has a section natural in the input of
the replacement functor. [GeneratorModelReplacement](Geometry/Geometry/GeneratorModelReplacement.lean)
specializes this to the three generator tests. Reading the resulting
objects, arrows and units gives exactly the algebraic replacement used
to construct the strict section. On a fibrant top-truncated input the
unit is an objectwise equivalence.

[NaturalSectionLemma](Geometry/Geometry/NaturalSectionLemma.lean)
compares the inclusion of the category of models with the actual
composite of the section and the cylinder realization. All arrows in

```
X → RX → ΛRX ← RZ → realized labels ← realized nerve ← completed cylinder
```

are natural transformations of Mathlib functors. Each vertex has
0-truncated top fibres. Every component has an inverse up to paths
in the enriched mapping spaces and is a weak equivalence in every
model structure constructed above. The section reflects as well as
preserves weak equivalences. The inverses on individual components
are not asserted to be natural.

### Enriched localization and Segalification

[InjectiveLocalization](WeakUnits/InjectiveLocalization.lean) gives a
functorial localization at **any small family of monomorphisms** on
the same kind of site. It produces a natural monomorphism into an
injectively fibrant local diagram. Precomposition with that map is a
trivial fibration on simplicial mapping spaces into any local object.
Here a local object is injectively fibrant and sees every generator
as a simplicial homotopy equivalence on mapping spaces.

* [BoundaryLifting](WeakUnits/BoundaryLifting.lean) reduces lifting
  against arbitrary inclusions to the boundaries of standard simplices.
  [EndpointTests](WeakUnits/EndpointTests.lean) uses two families of
  representable tests to obtain objectwise Kan complexes.
* [ResolutionComparison](WeakUnits/ResolutionComparison.lean) contracts
  the augmentation from the simplicial replacement over each comma
  category. [ResolutionAdjunction](WeakUnits/ResolutionAdjunction.lean)
  identifies ordinary extension problems from this resolution with
  extension problems into the homotopy right extension along the identity.
* [InjectiveFill](WeakUnits/InjectiveFill.lean) combines these tests with
  functorial attachment. [SegalReflector](WeakUnits/SegalReflector.lean)
  takes the core inclusions as generators and proves the mapping property
  for Segal fibrant targets. [SaturatedFibration](WeakUnits/SaturatedFibration.lean)
  characterizes the additional degeneracy test by a trivial fibration
  on the components of identities.
* [AlgebraicLocalization](WeakUnits/AlgebraicLocalization.lean) also
  chooses a filler for every map from a generating domain into the local
  object. The choices commute strictly with maps of inputs.

### Complete Segal replacement and the marked comparison (§§7, 13)

[CompletionGenerators](WeakUnits/CompletionGenerators.lean) gives
a small family of extension tests for complete Segal diagrams on Θₙ.
Two families impose the spine and the saturation conditions. For
the last family, [GlobeInverse](WeakUnits/GlobeInverse.lean) reduces
each inverse witness to two triangles and two paths over fixed endpoints.
[GeneratedPresheaves](WeakUnits/GeneratedPresheaves.lean) takes the
images of the coproducts of their representables with parameters.
Attaching cylinders at the invertible vertices of the resulting small
diagrams suffices in every finite dimension.

[CompleteReflector](WeakUnits/CompleteReflector.lean) gives a functorial
monomorphism to a complete Segal object that induces a trivial fibration
on maps into every complete target. [CompletedEquivalence](WeakUnits/CompletedEquivalence.lean)
detects the local equivalences by objectwise homotopy equivalences after
replacement. [SpecifiedCompletion](WeakUnits/SpecifiedCompletion.lean)
allows any additional small family of local monomorphisms with strictly
preserved fillers. Identifying all the generator attachments by shape
and transporting the chosen labellings along maps of computads is a
separate step in the construction of the functor Q.

[CompletedRealization](WeakUnits/CompletedRealization.lean) applies this
to the marked left Kan extension. It is a strict functor. Mapping into a
complete Segal target gives a trivial fibration onto the marked mapping
space, with [relative uniqueness](WeakUnits/RealizationAdjunction.lean).
[LambdaNaturality](WeakUnits/LambdaNaturality.lean) proves naturality
of the zigzag through the completion marking every invertible vertex.
For the span of the selected representative, the left leg induces an
objectwise equivalence and the two labelling squares commute strictly.
[RepresentativeEquivalence](WeakUnits/RepresentativeEquivalence.lean)
proves all three legs are pointwise equivalences and gives the pure
and rectangular mapping tests for the strict label.

### Kan extension on simplicial localizations (Lemmas 7.2 and 7.3)

[QuasiRectangleTheorem](Geometry/Geometry/QuasiRectangleTheorem.lean)
works in every dimension. The presheaf categories carry objectwise
weak equivalences. Their localizations are quasicategories presented
by marked nerves. The derived right extension is the ordinary right
extension of a functorial injective resolution. The ordinary left
extension along the positive inclusion already preserves weak
equivalences and monomorphisms.

Here is the universal property used in the proof. For a marked
localization `i : X → Y` and a comparison `a → b i` with target
quasicategory `Z`, postcompose with any map `t : Z → T` to another
quasicategory. For every `c : Y → T`, restriction and composition
induce a bijection from transformations `t b → c` to transformations
`t a → c i`, taken in the homotopy categories of the respective
functor quasicategories. The [comparison](Geometry/Geometry/DirectedComparison.lean)
is the directed simplex of the resolution. [Full faithfulness](Geometry/Geometry/UniversalDiagramArrow.lean)
of restriction and invertibility after resolving again prove the
bijection. The [dual test](Geometry/Geometry/AbsoluteStrictComparison.lean)
applies to the strict left extension.

For the positive and pure sites a single [localized prism](Geometry/Geometry/QuasiDensity.lean)
restricts exactly to the nerve of the ordinary density map. A component
is invertible precisely when that map is an objectwise weak equivalence.
[Recovery](Geometry/Geometry/QuasiDensityFamilies.lean) holds for every
simplicial family whose vertices are equivalent to Segal presheaves,
including the entire full subcategory they span. The hypotheses require
no compatible choice of representatives.

The [adjunction transfer](Geometry/Geometry/NerveDerivedAdjunction.lean)
keeps the unit equal to the transpose of the resolution. The same
counit works for every quasicategory target. Both [triangle identities](Geometry/Geometry/BothDirectedTriangles.lean)
are witnessed by two-simplices of the respective functor
quasicategories. They also act on [diagrams of arbitrary shape](Geometry/Geometry/AdjunctionOnAllDiagrams.lean).

For either [Kan adjunction](Geometry/Geometry/KanMappingComparisons.lean),
arbitrary objects on the two sides give a simplicial map between the
corresponding mapping spaces. Its construction applies transposition
to the [universal family of arrows](Geometry/Geometry/UniversalMappingMate.lean).
Each [choice](Geometry/Geometry/MappingAdjunction.lean) has a homotopy
inverse. Two choices are homotopic. After any parameter change,
the induced class is characterized by a [two-simplex](Geometry/Geometry/MappingMateCondition.lean)
whose other sides record the unit and the image of the given family.

For a source diagram and a target diagram of the same shape,
[rectangular restriction](Geometry/Geometry/RectangularFamilyComparison.lean)
induces a simplicial homotopy equivalence of mapping spaces if each
target vertex is equivalent to a Segal presheaf. The source diagram
is arbitrary. The proof identifies [constant diagram maps](Geometry/Geometry/TupleFamilyIso.lean)
with families of arrows and applies the bijection on transformation
classes to [two parameter spaces](Geometry/Geometry/MappingSpaceParameterTest.lean).
It gives a homotopy equivalence on realizations and isomorphisms of
all positive homotopy groups at each base point.

For ordinary localizations, [right](Geometry/Geometry/DerivedRectangleTheorem.lean)
and [left](Geometry/Geometry/DerivedLeftTheorem.lean) extension also
satisfy Mathlib's derived functor predicates. The proofs identify the
units of the derived adjunctions with the original comparison maps.

### Homotopy ends and rectangular density (Lemma 7.2)

[CoherentCone](WeakUnits/CoherentCone.lean) uses the Bousfield–Kan
formula for the homotopy limit of a contravariant simplicial diagram
on a small category. A string is evaluated at its first vertex. More
generally, the [homotopy end](WeakUnits/HomotopyEnd.lean) of a simplicial
bifunctor uses both the first and last vertices. These constructions
include all simplex operators and arbitrary vertical parameters.

* [SkeletonCells](WeakUnits/SkeletonCells.lean) gives the attachments
  by nondegenerate simplices in any simplicial set. [EndAssembly](WeakUnits/EndAssembly.lean)
  uses the attachments to assemble local solutions. [EndLifting](WeakUnits/EndLifting.lean)
  proves preservation of objectwise Kan fibrations and trivial fibrations.
* [InvariantEnd](WeakUnits/InvariantEnd.lean) proves homotopy invariance
  for Kan-valued bifunctors and diagrams. A mapping path factorization
  gives trivial fibrations to both ends of an objectwise equivalence.
* Restriction to a [reflective full subcategory](WeakUnits/ReflectiveLimit.lean)
  has an explicit simplicial homotopy inverse. [RelativeLimitLifts](WeakUnits/RelativeLimitLifts.lean)
  retains a prescribed boundary throughout the homotopies.
* [IntervalHull](WeakUnits/IntervalHull.lean) fills the skipped outer
  vertices, keeping the inner parameter and all of its maps.
  [IntervalReflection](WeakUnits/IntervalReflection.lean) proves the
  universal property. [IntervalLimit](WeakUnits/IntervalLimit.lean)
  reduces the right extension comparison to consecutive intervals.
* [SpineRestriction](WeakUnits/SpineRestriction.lean) compares the
  diagram on intervals to one joint per vertex and one family per
  column. [VertexContraction](WeakUnits/VertexContraction.lean) contracts
  each vertex index. [JointRetraction](WeakUnits/JointRetraction.lean)
  applies those contractions while fixing constant assignments.
  [FibrantPreimage](WeakUnits/FibrantPreimage.lean) lifts the resulting
  deformation through a Kan fibration.
* [CombineEquivalence](WeakUnits/CombineEquivalence.lean) identifies the
  fixed-joint subspace with the product of the edge homotopy limits
  over their common list of vertices. [EdgeLimit](WeakUnits/EdgeLimit.lean)
  contracts each indexing problem to the slice for the inner shape.
  [DensityStep](WeakUnits/DensityStep.lean) checks the equality of the
  resulting composite with restriction of the canonical comparison.
* [RectangularUnit](WeakUnits/RectangularUnit.lean) proves
  `Theta.Positive.Ran.density` for every injectively fibrant Segal
  presheaf on Θₙ. The comparison is the natural map to the
  [homotopy right extension](WeakUnits/RightExtension.lean) of its
  rectangular restriction. It is a simplicial homotopy equivalence
  at every shape. [FibrantDensity](WeakUnits/FibrantDensity.lean)
  derives all recursive spine and endpoint lifting tests from the
  injective and core tests using [suspended sieves](WeakUnits/SuspendedLifting.lean).

[GlobeDensity](WeakUnits/GlobeDensity.lean) proves
`Theta.Positive.Globes.lemma_7_2` in every finite dimension on both
positive sites. The Segal tests use the homotopy limit over inert
globes in a shape, with inert factorizations as arrows. On the pure
site every object and arrow of the test belongs to that site.

* [GlobeFamilies](WeakUnits/GlobeFamilies.lean) identifies compatible
  assignments with the iterated fibre product of vertex and column
  data. The proof includes the empty row and keeps both endpoints
  fixed when gluing a column.
* [GlobeComma](WeakUnits/GlobeComma.lean) identifies these data with the
  ordinary limit over the incidence category. [SubsiteDerived](WeakUnits/SubsiteDerived.lean)
  compares its unit with the coherent cone when the diagram on globes
  is injectively fibrant.
* [GlobeCriterion](WeakUnits/GlobeCriterion.lean) proves both directions
  of the equivalence with the recursive spine and endpoint conditions
  on injectively fibrant diagrams. [JointSpineLifts](WeakUnits/JointSpineLifts.lean)
  derives the necessary lifting properties. Replacement and homotopy
  invariance give the result for arbitrary Kan-valued diagrams.

[PureMapping](WeakUnits/PureMapping.lean) compares marked mapping
spaces by actual restriction of coherent transformations.

[DerivedRightUnit](WeakUnits/DerivedRightUnit.lean) gives the mate of
the replacement map under the ordinary right Kan adjunction. It is
weak exactly when the original coherent cone comparison is weak, for
objectwise Kan values on the restricted diagram.
[PositiveRan](Geometry/Geometry/PositiveRan.lean) verifies the pointwise
universal property in Mathlib. [MathlibRightUnit](Geometry/Geometry/MathlibRightUnit.lean)
identifies the actual comparison to Mathlib's chosen right Kan extension
after injective replacement. [Geometry.lemma_7_2](Geometry/Geometry/RectangularDerived.lean)
proves the equivalence for the two recursive tests on objectwise Kan
presheaves. On restrictions of a fibrant Segal Θ target the result on
both sites requires only the full target hypotheses. The comparison is
[natural in the presheaf](Geometry/Geometry/NaturalRightUnit.lean).

[Geometry.lemma_7_2_intrinsic](Geometry/Geometry/IntrinsicDensity.lean)
is the version for arbitrary Mathlib simplicial presheaves. It first
takes [functorial Kan models](Geometry/Geometry/DiagramKanModel.lean).
The Segal condition and the conclusion both test the natural map into
Mathlib's pointwise right Kan extension of a fibrant replacement. The
[unit calculation](Geometry/Geometry/DerivedDensityTest.lean) identifies
the mate of the replacement and proves that the canonical map realizes
to a homotopy equivalence at every shape.

### Positive left Kan extension (Lemma 7.3)

The [inductive construction](WeakUnits/PositiveNormalForms.lean) works
on every Θₙ. The retained vertices are the original column endpoints
and the [changes of reduced inner map](WeakUnits/RunProfile.lean).
This describes the [range of the residual](WeakUnits/RunRange.lean)
even for an empty string. [RunFactors](WeakUnits/RunFactors.lean)
constructs both maps. [RunEquality](WeakUnits/RunEquality.lean)
proves equality of the intermediate shapes and both factors on
the skeleton. Every component of the comma category has an initial object.

[PositiveKan](WeakUnits/PositiveKan.lean) constructs the simplicial
presheaf as a disjoint sum over the reduced arrows. It has the
[adjunction and monomorphism property](WeakUnits/PositiveAdjunction.lean).
The [enriched version](WeakUnits/EnrichedKan.lean) gives an isomorphism
on mapping simplicial sets. [PositiveFibrant](WeakUnits/PositiveFibrant.lean)
proves that restriction preserves the corresponding injective lifting test.

For the derived statement we use the diagonal of the simplicial
replacement with a simplex at the [last vertex](WeakUnits/LastVertex.lean)
of a string in the comma category. We construct the
[comparison](WeakUnits/PositiveColimit.lean) to the ordinary colimit
and prove its naturality in both variables. [PositiveDerived](WeakUnits/PositiveDerived.lean)
exhibits an objectwise simplicial deformation retraction over the
colimit using the [initial-object contraction](WeakUnits/BarContraction.lean).
No naturality in the shape is required of the reverse section.

[PositiveWeakMaps](WeakUnits/PositiveWeakMaps.lean) proves that both
the explicit extension and the bar construction preserve arbitrary
objectwise weak equivalences, using the two ends of a mapping cylinder.
[Geometry.lemma_7_3](Geometry/Geometry/WeakKanExtension.lean) applies to
any Mathlib simplicial presheaf on the positive subcategory. The
[coproduct formula](Geometry/Geometry/PositiveKan.lean) satisfies
the pointwise universal property. The [chosen left Kan extension](Geometry/Geometry/KanMonomorphisms.lean)
preserves monomorphisms and objectwise weak equivalences. The natural
[bar augmentation](Geometry/Geometry/KanColimits.lean) has a deformation
over each target after geometric realization, stable under arbitrary
topological base change.

### Families over an object space (§7)

For any simplicial set `S`, a Kan fibration over `S` gives a diagram on
its simplices. The value over a simplex σ of degree m is the Kan complex
of lifts of σ, with k-simplices parametrized by Δ[k]. Restriction to
each vertex is a trivial fibration. In the opposite direction,
[CartesianDiagonalFibration](WeakUnits/CartesianDiagonalFibration.lean)
takes the diagonal of an injectively fibrant cartesian family to a Kan
fibration over the same base. The proof trivializes the family over one
simplex, extends over a horn in a diagram of function complexes and
adjusts the extension to preserve the prescribed data strictly.

[ReconstructCartesianFamily](WeakUnits/ReconstructCartesianFamily.lean)
proves the objectwise comparison in one direction. In the other,
[LiftEvaluation](WeakUnits/LiftEvaluation.lean) gives two explicit
homotopies preserving the diagonal value. The transformations satisfy
the triangle identities and are natural for squares with changing base.
[FamilyLocalization](WeakUnits/FamilyLocalization.lean) proves the
inverse comparison on localizations for each fixed base.
[FamilyWeakEquivalences](Geometry/Geometry/FamilyWeakEquivalences.lean)
identifies the fibrewise test with weak equivalence on total spaces.
[SliceStraightening](Geometry/Geometry/SliceStraightening.lean) extends
the result to the whole Mathlib slice of simplicial sets over `S` by
functorial horn factorization. This supplies the space-valued family
comparison used with the bases of object tuples.

[SimplexSystemLocalization](WeakUnits/SimplexSystemLocalization.lean)
replaces the injective diagrams by contravariant functors on the
simplex category of `S` taking every arrow to a homotopy equivalence
of Kan complexes. The inverse takes the disjoint union in each degree
and applies injective replacement over the original base. The
comparison on individual fibres is natural, including on degeneracies.

[FamiliesAsFunctors](Geometry/Geometry/FamiliesAsFunctors.lean) uses
Mathlib's category of elements of `S`, whose arrows run in the
restriction direction. Its target consists of all simplicial-set
valued functors taking those arrows to weak equivalences. Localization
at objectwise weak equivalences gives the same result as localizing
the slice over `S`. The equivalence also holds on categories of diagrams
over each small marked index and commutes with restriction of that
index.

### Families with changing bases and operators

[IndexedLocalization](WeakUnits/IndexedLocalization.lean) allows the
base to be a presheaf of spaces varying functorially in a parameter.
A morphism acts on the parameter and on the total presheaf over the
induced base map. In the description by sections, each label has its
own value, and all simplex operators act on the values by homotopy
equivalences. Presheaf operators may change both the space of labels
and the values. The comparison uses global natural zigzags and gives
inverse functors after localization, also on small marked diagrams.

[IndexedFamilyCriterion](Geometry/Geometry/IndexedFamilyCriterion.lean)
shows that, when weak parameter maps induce objectwise weak
equivalences of bases, one can check the maps on all labelled values
by testing the maps of total spaces at each presheaf index.

### Functors on simplex labels

[LabelledSystemLocalization](WeakUnits/LabelledSystemLocalization.lean)
uses a category whose objects are triples of a presheaf index, a
simplex dimension and a simplex of the base at that index. An arrow
combines a presheaf arrow with a simplex operator. Contravariant
functors into Kan complexes must take operators at fixed presheaf
index to homotopy equivalences. Taking sections and taking the
diagonal of a resolved disjoint union are inverse after localization,
also for varying parameters and small marked diagrams.

[LabelledFamilyCriterion](Geometry/Geometry/LabelledFamilyCriterion.lean)
identifies weak maps of these functors by the parameter and the
Kan–Quillen weak equivalences of the reconstructed total spaces.

### Categorical algebras on object strings (§7)

[SegalStringLocalization](WeakUnits/SegalStringLocalization.lean)
restricts the comparison to families over the powers of a varying
Kan space and to diagrams over simplices of object strings. On both
sides the specified maps to products of consecutive hom objects must
be equivalences, including the empty product in degree zero.
[StringFibreIdentification](WeakUnits/StringFibreIdentification.lean)
identifies the inner presheaves at vertices, naturally in the string
operators and family maps. Restriction along simplex operators and
transport across components extend the test to all simplex labels.
[InnerStringModels](WeakUnits/InnerStringModels.lean) allows a
presented inner model such as complete iterated Segal spaces.

[SegalStringCriterion](Geometry/Geometry/SegalStringCriterion.lean)
reduces the test on total maps over an equivalence of object spaces
to the hom maps at pairs of vertices. The statement here concerns
the Segal condition. It imposes no completeness condition on the
outer direction.

### The object row and globularity (§7)

[GlobularFamilyLocalization](WeakUnits/GlobularFamilyLocalization.lean)
compares injectively fibrant outer simplicial presheaves with
homotopically constant object row to families over the object strings
whose zero row projects by equivalences. The forward functor splits
off the vertices for every simplex operator. The inverse forgets
the projection and applies injective replacement. For the inverse
comparison, [NormalizeObjectRows](WeakUnits/NormalizeObjectRows.lean)
replaces the totally degenerate row by the given object space in a
pushout. This makes the two maps of families natural without any
choice of representatives. [DegenerateRowPushout](Geometry/Geometry/DegenerateRowPushout.lean)
proves the pushout and its fibrant mapping square in the functor category.

### Category objects with specified inner homs (§7)

[CategoricalAlgebraLocalization](WeakUnits/CategoricalAlgebraLocalization.lean)
combines the object-row and string comparisons. On the presheaf side
one asks for a globular, injectively fibrant simplicial diagram with
the Segal condition and inner homs in the specified class.
[TupleSpineDetection](WeakUnits/TupleSpineDetection.lean) proves both
directions of the Segal test on fixed tuples. The result identifies
the two relative categories after localization, also for small marked
diagrams. [AlgebraValuesIso](Geometry/Geometry/AlgebraValuesIso.lean)
gives the natural isomorphism of inner presheaves at every tuple,
with the square for the spine map. [CategoryObjectMaps](WeakUnits/CategoryObjectMaps.lean)
tests a map on the object space and the homs at pairs of vertices.

### Detecting complete rows by the hom objects (§7)

[HomsDetermineRows](WeakUnits/HomsDetermineRows.lean) identifies the
recursive condition on all rows with the outer category-object and
completeness conditions and complete inner homs. It proves the same
criterion for the recursively truncated models.
[AxisOverAConstant](WeakUnits/AxisOverAConstant.lean) detects both the
identity components and the two-out-of-six condition in strict fibres.
The path argument uses the retraction of the identity map by the
source and path lifting over the common parameter.
[FibrewiseCompleteness](Geometry/Geometry/FibrewiseCompleteness.lean)
gives the weak-equivalence test on the identity comparison in simplicial sets.

### Completeness on the algebra side (§7)

[AlgebraEquivalences](WeakUnits/AlgebraEquivalences.lean) forms the
space of strings directly from the labelled simplices. The equivalence
arrows are the components of middle edges of triples for which both
binary composites belong to identity components. Completeness asks
that their source map to the given object space be a weak equivalence.
[WeakUnivalence](WeakUnits/WeakUnivalence.lean) transports this test
across weak equivalences before fibrant replacement.
[CompleteAlgebraCriterion](Geometry/Geometry/CompleteAlgebraCriterion.lean)
identifies the test in simplicial sets with completeness on the outer
axis in both directions.
[IteratedAlgebraTheorem](WeakUnits/IteratedAlgebraTheorem.lean)
gives inverse localizations in every positive height, including the
truncated models and small marked diagrams. The weak equivalences here
are still tested on objects and homs.

### Dwyer–Kan completion for category objects (§7)

[FibreWitnesses](WeakUnits/FibreWitnesses.lean) uses a triple labelled
by four alternating objects. Its two long edges must belong to unit
components in the prescribed endomorphism spaces.
[CompletionOnObjects](WeakUnits/CompletionOnObjects.lean) proves that
the completed object space identifies exactly the pairs admitting
these witnesses. The unit is fully faithful and meets every object
component. [DKCompletionLocalization](WeakUnits/DKCompletionLocalization.lean)
localizes at this intrinsic test. [GridDKCriterion](Geometry/Geometry/GridDKCriterion.lean)
gives the equivalent mapping-space test against all complete targets
on products of simplex categories, without completeness of the source
or target of the tested map.

### Localization of algebras at Dwyer–Kan equivalences (§7)

[AlgebraDwyerKan](WeakUnits/AlgebraDwyerKan.lean) tests the hom map
at each labelled pair and essential surjectivity by the existence
of alternating triples in the target. The base need not be discrete.
[AlgebraDKLocalization](WeakUnits/AlgebraDKLocalization.lean) proves
that completion and the inclusion of complete algebras are inverse
after localization, also on small marked diagrams. On the complete
side the weak maps are exactly those inducing equivalences on the
object space and all the hom objects.
[AlgebraDKMapping](Geometry/Geometry/AlgebraDKMapping.lean) compares
the tests with weak equivalences of simplicial sets.

### A strict completion map for labelled algebras (§7)

[DirectAlgebraCompletion](WeakUnits/DirectAlgebraCompletion.lean)
constructs a natural map to the completed algebra. It passes through
sections of the total family and normalizes the degenerate row before
completing the outer category. The map is fully faithful and essentially
surjective. It is a levelwise equivalence precisely for a complete source.
[DirectCompletionLocalization](WeakUnits/DirectCompletionLocalization.lean)
uses this same map for both inverse comparisons.
[AlgebraObjectComponents](Geometry/Geometry/AlgebraObjectComponents.lean)
identifies the quotient of objects by equivalence naturally with the
components of the completed object space.

### Arbitrary products of completion maps (Proposition 7.4)

[CompletionByTuples](WeakUnits/CompletionByTuples.lean) recovers the
Segal condition and the hom conditions on a reduced source from a map
to a complete target and equivalences on every fixed string. Surjectivity
on components then gives the mapping property. For a monomorphism the
restriction on mapping spaces is a trivial fibration.
[ProductCompletions](WeakUnits/ProductCompletions.lean) applies this
test to arbitrary products, including the empty product. It also proves
that a product of Dwyer–Kan equivalences between category objects is a
Dwyer–Kan equivalence.
[OuterProductComparison](Geometry/Geometry/OuterProductComparison.lean)
identifies the pointwise weak equivalence to the categorical product of
the completions by its projections.

### Disjoint unions of completion maps (Proposition 7.4)

[CoproductTupleFibres](WeakUnits/CoproductTupleFibres.lean) separates
tuples within a single summand from tuples meeting different summands.
In the first case inclusion gives a bijection on every simplicial degree
of the fibre. In the second case both fibres are empty.
[CoproductCompletions](WeakUnits/CoproductCompletions.lean) proves the
completion and mapping properties for arbitrary disjoint unions. The
comparison runs from the sum of the completions to the completion of
the sum. [OuterCoproductComparison](Geometry/Geometry/OuterCoproductComparison.lean)
characterizes it by the coproduct injections and proves it is a
pointwise weak equivalence.

### Mapping spaces between completions (§7)

[CompletedMappingSpaces](WeakUnits/CompletedMappingSpaces.lean) uses
the simplicial presheaf mapping space between the two outer completions.
It is Kan and invariant in both variables. Restricting along the unit
in the source gives a trivial fibration.
[DerivedFamilyTests](Geometry/Geometry/DerivedFamilyTests.lean) proves
the Kan–Quillen equivalences for maps into arbitrary products and out
of arbitrary disjoint unions, with the projections and injections given
by the completed maps. [CompletedComponentTests](Geometry/Geometry/CompletedComponentTests.lean)
shows that one surjectivity test and one injectivity test on connected
components suffice to detect a Dwyer–Kan equivalence. Precomposition
uses the source as the surjectivity test object and the target for
injectivity. Postcomposition reverses their roles.

### Cones in the Dwyer–Kan localization (§7)

[FaithfulModelMaps](WeakUnits/FaithfulModelMaps.lean) transports a
simplicial mapping space along a faithful relative functor inducing an
equivalence of infinity categories. The comparison agrees exactly with
the canonical point of every ordinary arrow. It respects composition
and the two whiskering maps up to homotopy.
[OuterArrowCorrespondence](Geometry/Geometry/OuterArrowCorrespondence.lean)
applies this to outer completion. [OuterLocalizationLimits](Geometry/Geometry/OuterLocalizationLimits.lean)
tests the product and disjoint union cones on the actual arrow fibres
of the localized complete Segal space. The tests induce equivalences
on geometric realizations and isomorphisms on all based homotopy groups.
[LocalizedMappingCones](Geometry/Geometry/LocalizedMappingCones.lean)
exhibits their codomains as limits of the families of arrow fibres.

### Labelled arrows before and after normalization (§7)

[FaithfulDiagonal](WeakUnits/FaithfulDiagonal.lean) recovers a
bisimplicial map from its diagonal by splitting the two ordinal
projections from a common larger ordinal. [FaithfulAssembly](WeakUnits/FaithfulAssembly.lean)
recovers the base map of a labelled family from its total map using
the trivial fibration in degree zero. The resulting faithful functor
gives a [mapping-space comparison](Geometry/Geometry/LabelledArrowCorrespondence.lean)
with the localization of labelled algebras. It fixes all ordinary
arrows and preserves composition up to homotopy.
[LabelledArrowClasses](Geometry/Geometry/LabelledArrowClasses.lean)
detects equality of two such arrows in the homotopy category of the
diagonal, both with the original total model and with the model used
for the direct normalized completion map.

### Marked realization before fibrant replacement (§7, Proposition 7.4)

We mark vertices of a positive simplicial presheaf at the upper
objects of a family of arrows. [MarkedPresentation](WeakUnits/MarkedPresentation.lean)
constructs the extension and its labelling. For **every** simplicial
parameter, a family extends precisely when the marked images admit
paths to degeneracies. [MarkingPushout](WeakUnits/MarkingPushout.lean)
also proves uniqueness once all endpoints and paths are fixed.

On the full site [CompleteFullMarks](Geometry/Geometry/CompleteFullMarks.lean)
completes the pushout for any family of marked vertices. Its inclusion and
action on marked maps agree with the explicit simplicial construction.
[MarkAllEquivalences](Geometry/Geometry/MarkAllEquivalences.lean) marks all
equivalences, defining a functor and a natural transformation into it.
At complete objects its components are pointwise weak equivalences.

For a marked label into a complete target,
[LambdaComparison](Geometry/Geometry/LambdaComparison.lean) sends its
adjoint to a map of completed pushouts. The two induced labels are equal
as maps of positive presheaves. This leg is a weak equivalence exactly
when the label has the marked universal property.
[LambdaNaturality](Geometry/Geometry/LambdaNaturality.lean) proves
naturality for commuting squares and invariance of top truncation.

[DiagramLabels](Geometry/Geometry/DiagramLabels.lean) packages both
legs as natural transformations on an arbitrary index category. The
criterion is objectwise and the equality of labels holds on the nose.

[CylinderExtension](Geometry/Geometry/CylinderExtension.lean) proves
that a label extends to the realized source exactly when it is marked.
Any map giving this label, even just on components, is pointwise weak
exactly when the label presents the target. For strict extensions,
[CylinderRelative](Geometry/Geometry/CylinderRelative.lean) constructs
a single homotopy between any two, constant on the entire label.
This applies to the comparison after composing with the target unit.

[LabelsOfMaps](Geometry/Geometry/LabelsOfMaps.lean) recovers the criterion
for actual natural transformations. Objectwise existence of weak
representatives already suffices for the natural zigzag. Truncation
passes across it, and [LabelSquares](Geometry/Geometry/LabelSquares.lean)
proves that both diagrams detect exactly the same weak arrows.

[LambdaOnModels](Geometry/Geometry/LambdaOnModels.lean) restricts the
construction to top-truncated complete objects. The functor preserves
and reflects weak equivalences. [LambdaOnDiagrams](Geometry/Geometry/LambdaOnDiagrams.lean)
gives the two strict changes of relative diagrams over the same marked
index for any family of compatible universal labels into such targets.

[LabelledEnrichedDiagrams](Geometry/Geometry/LabelledEnrichedDiagrams.lean)
applies this to strict four-dimensional enrichments over a small
relative index. For two independently labelled diagrams a single
strict DK span exists exactly when the target diagrams are joined by
a zigzag of objectwise weak natural transformations. This includes the
case where the two labels take values in one common diagram.

* [FirstCollapse](WeakUnits/FirstCollapse.lean) supplies all the globe
  collapses and their two sections in each dimension.
  [RectangularDisks](WeakUnits/RectangularDisks.lean) represents each
  collapse by a rectangular arrow. [DetectMarking](WeakUnits/DetectMarking.lean)
  proves that rectangular restriction detects the marked condition.
* On a target we require each degeneracy image to include by a vertical
  trivial inclusion into the **union of components it meets**.
  [CompleteDegeneracy](WeakUnits/CompleteDegeneracy.lean) derives a
  deformation fixed on the entire image. [MarkingLifts](WeakUnits/MarkingLifts.lean)
  extends paths to degeneracies relative to arbitrary parameter subobjects.
* [GlobeCollapses](WeakUnits/GlobeCollapses.lean) proves that for a
  Segal fibrant target with this test, restriction to marked maps is
  a trivial fibration with a fibrewise contraction. The extension and
  labelling are [strictly functorial](WeakUnits/MarkedFunctor.lean).
  The [comparison](WeakUnits/MarkedNaturality.lean) is natural in the
  target as well as the source.

### Derived mapping spaces (Proposition 7.4)

#### Naturality in both variables

For a marked positive diagram and a fibrant complete target, the five
complexes are maps out of the cylinder, strict valid labels, and the
three derived complexes on the positive, pure and rectangular sites.
[MarkedBivariant](WeakUnits/MarkedBivariant.lean) and [BivariantRestrictions](WeakUnits/BivariantRestrictions.lean) prove the interchange law and the restriction squares.
[MarkedPairs](Geometry/Geometry/MarkedPairs.lean), [MarkedMappingFunctors](Geometry/Geometry/MarkedMappingFunctors.lean) and [MarkedNaturalComparisons](Geometry/Geometry/MarkedNaturalComparisons.lean) give the bifunctors and the natural triangle.
[BivariantEquivalences](Geometry/Geometry/BivariantEquivalences.lean) identifies the composite with direct restriction after inverting
weak equivalences. [MarkedPairChanges](Geometry/Geometry/MarkedPairChanges.lean), [MappingComparisonChain](Geometry/Geometry/MappingComparisonChain.lean) and [MarkedTestSources](Geometry/Geometry/MarkedTestSources.lean) prove invariance under joint
changes of arguments and detection by all complete targets. [MappingOnLocalizations](Geometry/Geometry/MappingOnLocalizations.lean) and
[DescendedComparisons](Geometry/Geometry/DescendedComparisons.lean) transport the triangle to the product of the ordinary localizations.

For quasicategories, [ProductMarkings](Geometry/Geometry/ProductMarkings.lean), [CurriedMarkings](Geometry/Geometry/CurriedMarkings.lean) and [ProductDiagramEquivalences](Geometry/Geometry/ProductDiagramEquivalences.lean) identify inversion of the
paired marking with inversion in each variable when identities are
marked. [QuasiProductLocalization](Geometry/Geometry/QuasiProductLocalization.lean) gives strict extensions for products of units with the
strict extension property. [WeakExtensionCriterion](Geometry/Geometry/WeakExtensionCriterion.lean) and [ArbitraryProductLocalization](Geometry/Geometry/ArbitraryProductLocalization.lean) prove the full universal
property of the product for arbitrary localization units. [MarkedCategoryProduct](Geometry/Geometry/MarkedCategoryProduct.lean), [CanonicalMarkedNerve](Geometry/Geometry/CanonicalMarkedNerve.lean)
and [MarkedNerveTransformations](Geometry/Geometry/MarkedNerveTransformations.lean) apply this to nerves and to objectwise weak transformations.
[QuasiMarkedArguments](Geometry/Geometry/QuasiMarkedArguments.lean), [QuasiMarkedFactorization](Geometry/Geometry/QuasiMarkedFactorization.lean) and [SpaceValuedBifunctors](Geometry/Geometry/SpaceValuedBifunctors.lean) give a common factorization of the mapping spaces
and uniqueness up to natural equivalence. The contravariant variable
is presented by localizing the opposite category at the opposite marks.

#### One coherent comparison

[CurriedVertices](Geometry/Geometry/CurriedVertices.lean), [NerveFamilies](Geometry/Geometry/NerveFamilies.lean) and [MarkedFamilyDescent](Geometry/Geometry/MarkedFamilyDescent.lean) descend entire families, including their
higher simplices. [AllMappingTests](Geometry/Geometry/AllMappingTests.lean) takes the family indexed by the full category
of tests. [MarkedComparisonSimplex](Geometry/Geometry/MarkedComparisonSimplex.lean) and [MarkedComparisonEdges](Geometry/Geometry/MarkedComparisonEdges.lean) give a four-simplex whose consecutive edges
are projection, the passage to derived labels and the two restrictions.
Its long edge is direct rectangular comparison. [LocalMappingFamily](Geometry/Geometry/LocalMappingFamily.lean) recovers each
original bifunctor on restriction. [CoherentMappingChain](Geometry/Geometry/CoherentMappingChain.lean) shows that the four consecutive
edges and the long edge are equivalences after localization.

For the recursively enriched source in dimension `n+1`, [EnrichedMarkedTests](Geometry/Geometry/EnrichedMarkedTests.lean) detects
the DK condition by any of the five complexes as the target varies.
[EnrichedSpaceComparisons](Geometry/Geometry/EnrichedSpaceComparisons.lean) supplies the coherent comparison on the localized inputs and
combines it with all five detection statements in
`proposition_7_4_coherent`.

#### Detection on the localized source

[ReversedHorns](Geometry/Geometry/ReversedHorns.lean) transports Mathlib's horn identity across the opposite involution.
[ReversedEquivalences](Geometry/Geometry/ReversedEquivalences.lean) and [OppositeLocalization](Geometry/Geometry/OppositeLocalization.lean) prove that reversal preserves equivalences and the
localization property. [OppositeNerve](Geometry/Geometry/OppositeNerve.lean) and [ContravariantLocalization](Geometry/Geometry/ContravariantLocalization.lean) identify the localization of
the opposite category with the opposite of the localized category.
[ContravariantMappingSpaces](Geometry/Geometry/ContravariantMappingSpaces.lean) constructs the comparison with the latter as its first input.

[SaturationOfSpaces](Geometry/Geometry/SaturationOfSpaces.lean) detects weak equivalences in any localization of simplicial sets
by taking homotopy classes after Kan replacement. [MappingEdgeTests](Geometry/Geometry/MappingEdgeTests.lean) and [LocalizedTargetDetection](Geometry/Geometry/LocalizedTargetDetection.lean) show
that testing all complete targets amounts to asking whether a single
natural transformation of space-valued functors is invertible.
[LocalizedDKTest](Geometry/Geometry/LocalizedDKTest.lean) gives this criterion for strict arrows in every positive dimension.

In dimension four we can test an arbitrary edge of the localization.
[TestingAllArrows](Geometry/Geometry/TestingAllArrows.lean) represents homotopy classes of maps of complete fibrant models
by actual arrows. [ConservativeOnStrictMaps](Geometry/Geometry/ConservativeOnStrictMaps.lean) transports the test along a relative functor
inducing an equivalence of ordinary localizations. [FourArrowTest](Geometry/Geometry/FourArrowTest.lean) applies this
to the section from Theorem 1.2. Consequently [ConservativeMappingSpaces](Geometry/Geometry/ConservativeMappingSpaces.lean) and [MappingTestsInDimensionFour](Geometry/Geometry/MappingTestsInDimensionFour.lean) show
that each of the five contravariant functors reflects equivalences.
The result holds for arbitrary choices of localization units.

#### Site computations

[MarkedRectangles](WeakUnits/MarkedRectangles.lean) proves
`Disks.marked_chain` for **every** positive simplicial presheaf and
every choice of marked vertices on its globes. Both comparisons and
their composite are simplicial homotopy equivalences. The maps are
[natural in both arguments](WeakUnits/RectangularNaturality.lean).

* [DerivedAdjunction](WeakUnits/DerivedAdjunction.lean) identifies maps
  into the homotopy right extension with the homotopy end of function
  complexes. [EnrichedFibrancy](WeakUnits/EnrichedFibrancy.lean) proves
  that the extension of an objectwise Kan diagram is injectively fibrant.
* A [Kan fibration](WeakUnits/KanEquivalence.lean) satisfies lifting
  against every monomorphism exactly when it is a simplicial homotopy
  equivalence. We allow a finite zigzag of homotopies in each direction.
  [DiagramHomotopy](WeakUnits/DiagramHomotopy.lean) transfers objectwise
  homotopy equivalences of injectively fibrant targets to maps out of
  any source.
* [CoherentRestriction](WeakUnits/CoherentRestriction.lean) identifies
  the comparison with restriction followed by the canonical map into
  the homotopy end. [CoherentMarking](WeakUnits/CoherentMarking.lean)
  evaluates coherent transformations on the constant strings at each
  globe. [ComponentRestriction](WeakUnits/ComponentRestriction.lean)
  restricts the equivalence to the required unions of components.

This uses the local completeness test on globes.
[FiniteMapping](WeakUnits/FiniteMapping.lean) composes these equivalences
with the completed marked adjunction. [RecursiveRealization](WeakUnits/RecursiveRealization.lean)
also gives the four-dimensional version in the original coordinates
used to construct the relative section. The translations are tested by
families of triangles in the same Θ model.
The proof constructs unitalization internally. The diagonal comparison
with complete iterated Segal spaces is given above.

[MarkedSubspaces](Geometry/Geometry/MarkedSubspaces.lean) describes the
marked components on geometric realization by continuous evaluation and
paths to the degeneracy images. The projection to the strict marked
mapping space has a fibrewise contraction stable under arbitrary base
change. [MarkedComparison](Geometry/Geometry/MarkedComparison.lean)
gives the homotopy equivalences from there through the positive, pure
and rectangular spaces. The comparison along the pure site agrees with
direct restriction as a continuous map. The squares for changing the
source and target commute at each step by
[MarkedNaturality](Geometry/Geometry/MarkedNaturality.lean).
[HomComponentCriterion](Geometry/Geometry/HomComponentCriterion.lean)
tests the Dwyer–Kan condition on the maps of path components of the
successive realized homs.

### Dwyer–Kan equivalences and labelled maps (§§7, 8 and 13)

[DwyerKan](WeakUnits/DwyerKan.lean) characterizes equivalences between
complete Segal objects on Θₙ₊₁. The test consists of surjectivity on
components of the object space and an equivalence on each hom presheaf
over a specified pair of objects. The reverse implication after
completion also holds for Segal fibrant inputs satisfying the same test.

[GlobularCriterion](WeakUnits/GlobularCriterion.lean) iterates this
criterion for four levels of labelled homs. For a strict map compatible
with the actual labels in the sense of
[RepresentativeMap](WeakUnits/RepresentativeMap.lean), the target
transformation is an equivalence exactly when the strict map is weak.
[RepresentativeSquares](WeakUnits/RepresentativeSquares.lean) checks the
four intervening squares. [RepresentativeFunctor](WeakUnits/RepresentativeFunctor.lean)
proves preservation of all four unit classes, even for maps which are
not weak equivalences. [MappedRepresentative](WeakUnits/MappedRepresentative.lean)
constructs these maps from compatible substitutions.

### Change of generators and refinement (§§4 and 13)

[ConicalCovering](WeakUnits/ConicalCovering.lean) proves that a covering
between two preorders satisfying the simplicial cone extension test is
an isomorphism. In [GroupoidKan](WeakUnits/GroupoidKan.lean) the groupoid
of subsets and bijections passes the test for fibrancy. A cone on the
local system of lifts then identifies every fibre with one fixed set.
Connectedness of the total space makes this set a singleton.

[VertexOccurrences](WeakUnits/VertexOccurrences.lean) proves that all
globes of the domain whose images cover a given target globe are
connected by face inclusions. [ExpansionLift](WeakUnits/ExpansionLift.lean)
uses this to assemble unique active lifts from the lifts at inert globes.
[RefinementInduction](WeakUnits/RefinementInduction.lean) applies the
covering result to proper presentation orders and inducts on the three
generator counts. Its hypotheses include preservation of reduced cells,
lifting over the starting part, rigidity, and the cone conditions in the
source and target. [FreeErasure](WeakUnits/FreeErasure.lean) and
[ComputadGeometry](WeakUnits/ComputadGeometry.lean) verify the lifting
and refinement conditions for words, planar diagrams and volumes.
[FreeBoundary](WeakUnits/FreeBoundary.lean) separates repeated boundary
incidences. [UniformAttachments](WeakUnits/UniformAttachments.lean)
uses the resulting unlabelled attaching shapes for every target.
[GeneratorReplacement](WeakUnits/GeneratorReplacement.lean) supplies
functorial choices of extensions. [AlgebraicTower](WeakUnits/AlgebraicTower.lean)
constructs substitutions preserving those choices.

### Maps between free computads (§5, remark after Theorem 1.3)

[GeneratorLiftingTheorem](WeakUnits/GeneratorLiftingTheorem.lean)
starts with a map of the final nerves. Its equations on generators
supply the intermediate maps by freeness. A boundary in a source
skeleton factors uniquely through the corresponding lower skeleton
in the target. Induction then lifts all active operators. On strict
functors the point condition is automatic.
[StrictDecompositionLifting](WeakUnits/StrictDecompositionLifting.lean)
requires only the tests on generating arrows, faces and three-cells.

[ComputadGeneratorCategory](Geometry/Geometry/ComputadGeneratorCategory.lean)
identifies the category of substitutions between partition models with
that of generator-preserving strict functors between the associated
free objects. [StrictGeneratorTransport](Geometry/Geometry/StrictGeneratorTransport.lean)
keeps the same domains and the same refinement arrows on both the
full and proper presentation categories of each fixed composite.
[ThreeGeneratorPairs](Geometry/Geometry/ThreeGeneratorPairs.lean)
identifies the induced inclusions of boundaries into the attaching
presheaves at all three heights. The isomorphisms come from the
maps on the colimit cocones.

The unlabelled shape computad in [FullShapeErasure](WeakUnits/FullShapeErasure.lean)
has one generating three-cell for every parallel pair of full diagrams.
[SubstitutionFullness](WeakUnits/SubstitutionFullness.lean) lifts the
three-column test and recovers the middle path. No decomposition into
selected diagrams is required. [UnmarkedLayers](WeakUnits/UnmarkedLayers.lean)
uses this terminal object to fix the three sets of shapes. Transport to
any free tower recovers exactly the union of the lower nerve and the
images of the generating disks.

For a local target and a simplicial inclusion, one can prescribe labels
on the smaller parameter space across the entire nerve.
[NaturalAttachmentTheorem](WeakUnits/NaturalAttachmentTheorem.lean)
extends the labels on the attaching source while retaining those values.
The choices are made before the computad is specified. They commute
strictly with generator-preserving maps, including maps identifying
several generators. The last test in [ComputadChallenge](ComputadChallenge.lean)
checks these quantifiers and uniqueness of both lower maps.

### Functorial resolution of strict structures (§§8, 12–14)

The following comparison is internal to the algebraic model. Its objects
have strict same-dimensional products, recursive identity classes and
compatibility of these classes with lower products. Morphisms are
[strict maps](WeakUnits/StrictMaps.lean) preserving the identity actions.
The [marking](WeakUnits/CoherentMaps.lean) tests classes at every fixed
boundary, including the empty boundary of objects. The theorem
[StrictMap.local_test_iff_truncations](WeakUnits/LocalEquivalence.lean)
shows that bijections on top fibres and surjectivity up to the recursive
relation in every lower fibre are equivalent to preservation of identity
actions and equivalences on all ordinary truncations.

[Functorial](WeakUnits/Functorial.lean) constructs the map between two
resolutions by extending the map of generating labels. It proves uniqueness
among lifts sending symbols to symbols and derives the identity and
composition laws. The projections are natural on the entire strict category.

[Coreflection.nerve_equivalence](WeakUnits/Coreflection.lean) is the
separately compared general criterion. Given a relative endofunctor
landing in a full subcategory, a natural weak transformation to the identity
and the stated composition and cancellation laws, the relative nerve maps
have inverse composites up to vertical simplicial homotopy. No adjunction
is required. [FreeComparison](WeakUnits/FreeComparison.lean) applies this
criterion to the full subcategory of sources of resolutions. Its morphisms
need not preserve generators. The theorems `ordinary_equivalence` and
`bisimplicial_equivalence` give the ordinary localization comparison and
the two homotopies without assuming a comparison span. This result allows
one to work with free lower layers within the strict model. It does not
identify that model with the category of complete Segal Θ₄-spaces.

### Positive two-cells, signed corners and event orders (§§2–3)

[Rewriting](WeakUnits/Rewriting.lean) keeps the two words on either side of
a generator in each step. Every rule consumes and produces a nonempty word.
[WordFree](WeakUnits/WordFree.lean) proves the universal property of
the exchange quotient for assignments fixing edge words. The model has a
single alphabet of edges. It allows repeated labels and arbitrary positive
arity and coarity.

* [PlaneOrder](WeakUnits/PlaneOrder.lean) constructs an integral drawing
  of each legal history. The drawing induces a strict order by reachability
  through the wires. The linear extensions correspond bijectively to
  histories, including when box labels coincide. [BlockIdentity](WeakUnits/BlockIdentity.lean)
  recovers the port lists and internal cell of a full region from its boxes.
* [Simultaneous](WeakUnits/Simultaneous.lean) proves existence and
  uniqueness of ordinary linear contexts. Its proof first names all the
  singletons, then erases the auxiliary names. [Tracking](WeakUnits/Tracking.lean)
  identifies each fibre of the map forgetting passive box labels.
* [PortOrderSpecification](WeakUnits/PortOrderSpecification.lean) states
  Lemma 2.1 using numbered input and output ports alone. External inputs and
  the output port of each box determine the next consumer or the external
  output. [FeedingGraph](WeakUnits/FeedingGraph.lean) recovers exactly the
  directed edges of a drawing. [PortRigidity](WeakUnits/PortRigidity.lean)
  proves that every endomorphism preserving the input positions and the
  internal port connections is the identity. [ReadPortHistory](WeakUnits/ReadPortHistory.lean)
  reconstructs a history from the ordered input, incidence, rules and schedule.
* [ContractionCriterion](WeakUnits/ContractionCriterion.lean) and
  [TwoHoleContexts](WeakUnits/TwoHoleContexts.lean) apply Lemmas 2.2 and 2.3
  to prescribed full regions. Boxes outside the named regions can remain
  ordinary. A simultaneous context is unique for the prescribed supports.
  [PortContraction](WeakUnits/PortContraction.lean) uses the directed edges
  defined directly on ports in its contraction test.
  [ContextSpecification](WeakUnits/ContextSpecification.lean) checks both
  criteria on the input history. A one-hole or two-hole witness is a
  linear history with the specified expanded supports. Uniqueness is up to
  exchanges of disjoint steps, with the given hole names kept fixed.
* [TypedPortTheorem](WeakUnits/TypedPortTheorem.lean) fixes the two objects
  at each occurrence throughout the linear extensions.
  [ManyObjectContexts](WeakUnits/ManyObjectContexts.lean) deduces the
  incidence of each hole from its original filling. This also covers
  alternative histories and alternative fillings with the given sides.
  [TypedSubstitutions](WeakUnits/TypedSubstitutions.lean) recovers the
  original two-arrow and both external one-arrows after substitution.
  In the mathlib library, [PortOccurrenceOrder](Geometry/Geometry/PortOccurrenceOrder.lean)
  identifies the subdivision order with port reachability.
  [TypedCutTheorem](Geometry/Geometry/TypedCutTheorem.lean) proves that
  cutting a linear extension at any rank produces the unique typed pair
  with that support. Prescribing the two histories recovers the extension.
  [TypedContractionTheorem](Geometry/Geometry/TypedContractionTheorem.lean)
  tests simultaneous substitution on this same finite partial order.
* [CubeAssembly](WeakUnits/CubeAssembly.lean) constructs the unique cube
  from pairwise compatible signed replacements at a common vertex.
  [Braid](WeakUnits/Braid.lean) proves both braid routes by using two
  different vertices. [SquareSyntax](WeakUnits/SquareSyntax.lean) expresses
  the test directly by substitution on lists. [OrderSyntax](WeakUnits/OrderSyntax.lean)
  compares the resulting exchanges with a finite strict order. The standalone
  question includes no hypotheses on the existence of square or braid lifts.
* [ThreeOrder](WeakUnits/ThreeOrder.lean) treats the quotient of legal
  paths by these squares. [TopOrder](WeakUnits/TopOrder.lean) identifies
  lists of nonidentity factors for actual top-direction products in both
  dimensions with strict chains of proper nonempty ideals. The empty chain
  represents the one-factor list. Refinement is inclusion of chains.
* [LowerProducts](WeakUnits/LowerProducts.lean) constructs both lower
  products on the quotient. [DisjointOrder](WeakUnits/DisjointOrder.lean)
  proves the disjoint-union law and [ProductNames](WeakUnits/ProductNames.lean)
  identifies the occurrences under changes of history.
* [Flatten](WeakUnits/Flatten.lean) gives inverse functions between
  discrete three-arrows and two-cells over the enlarged alphabet, including
  stationary boxes. [FlatProducts](WeakUnits/FlatProducts.lean) verifies
  compatibility with both lower products.
* [LowerLaws](WeakUnits/LowerLaws.lean) and
  [TopInterchange](WeakUnits/TopInterchange.lean) establish the strict
  laws. [UniversalThree](WeakUnits/UniversalThree.lean) proves initiality
  over edge words and faithfulness for both planar alphabets.
  [WalkComputad](WeakUnits/WalkComputad.lean) restricts to composable walks
  in a directed graph, with unique extension for assignments of values
  indexed by legal boundaries. This argument uses relative sections over
  the cell model.
* [BasedSquares](WeakUnits/BasedSquares.lean) and
  [BasedOrder](WeakUnits/BasedOrder.lean) prove Lemma 3.1 and Theorem 3.2
  for the many-object computad. The same numbered occurrences index
  the legal readings and the flags of ideals. [TopStringFlags](WeakUnits/TopStringFlags.lean)
  identifies these flags with composable lists at the specified endpoints.
  Identities correspond exactly to an empty event set.
  [RegisteredSchedule](WeakUnits/RegisteredSchedule.lean) uses the very same
  event indices as the subdivision functor. In the geometry package,
  [OccurrenceHistories](Geometry/Geometry/OccurrenceHistories.lean) gives a
  bijection between order-preserving bijections to a finite ordinal and
  based sequential histories. [OccurrenceExchange](Geometry/Geometry/OccurrenceExchange.lean)
  characterizes the unique swap at a specified position by incomparability.
  [OccurrenceRefinement](Geometry/Geometry/OccurrenceRefinement.lean) identifies
  the refinement order on lists of nonidentity factors with sublist
  inclusion on strict chains in the open interval between the empty and
  full lower sets. Removing the one-term list removes exactly the empty chain.
* [OccurrenceAssembly](WeakUnits/OccurrenceAssembly.lean) records changes
  of presentations inside iterated substitutions, including both unit
  laws, associativity and middle-four interchange. Tagging individual
  generators distinguishes repeated letters. [IntrinsicProductOrder](WeakUnits/IntrinsicProductOrder.lean)
  proves Lemma 3.3 with a unique induced bijection in both directions
  for every presentation of the product.
* [FreeAntichains](WeakUnits/FreeAntichains.lean) proves Lemma 3.4 for the
  original directed graph. The inverse maps preserve endpoints, identities,
  both kinds of generating letters and both products. The extension theorem
  allows maps of the underlying graph and arbitrary values on the added
  generators with the required faces.

### Subdivisions by strict functors (§4)

`StrictLabelDimension` measures a globular arrow by the least dimension
of a free globe through which the corresponding strict functor factors.
The minimum exists and agrees with reduction of the nerve label.
`StrictPrincipal` proves that preservation of the total composite is
equivalent to activity. In `Geometry.StrictCharts` a morphism is a strict
functor between the two shapes, commuting with both the labels and
the principal arrows. For an effective target the comparisons with the
labelled categories are isomorphisms before and after deletion of the
globe. Neither comparison uses thinness. A refinement preserves generator
dimensions, and every chart has the dimension of its principal arrow.

For a free strict three-category `P`, an arrow can be supplied directly
as a strict functor from the three-globe. The theorem `stratification` in
`WeakUnits/PrincipalStrata.lean` separates
objects from the three positive strata. Images of the original generators
are computed by applying the skeleton inclusions to the internal cells.
`Geometry.StrictComputadCharts` identifies the strict subdivision
category with the ambient one and computes the operator on each morphism.
`StrictComputad.proposition_4_3` proves contractibility of the ordinary
nerve realization for a positive-dimensional nongenerator.
The same module proves that the initial globe is precisely the object
removed, and that the proper category is empty exactly for objects and
generators.

The two cases of Lemmas 4.1 and 4.2 are in `PlaneCuts` and
`VolumeCuts` in [StrictChartPartitions](Geometry/Geometry/StrictChartPartitions.lean).
The base is the full subcategory of strict charts whose columns
(respectively, strings within the columns) have at most one top cell.
The isomorphism to the Grothendieck construction lies over the
collapse of top strings. This collapse is a right adjoint and retracts
the inclusion of base charts. The punctured comparison is induced by
a functor to the categorical join with the punctured full subcategory.

**The top factors in the join.** The supports used by the subdivision
comparison [recover each strict chain](Geometry/Geometry/NonemptyCutChains.lean)
of proper nonempty lower sets. The [resulting comparison](Geometry/Geometry/LowerSetJoin.lean)
has the nonempty chains of the actual box or event order as its left
factor. For three-cells it also gives the join with the poset of
nontrivial strings of composable internal three-cells from Theorem 3.2.
[The order isomorphism](Geometry/Geometry/CutOrderCategories.lean) computes
membership of each cut and preserves the order of refinement.

**The slots in Lemma 4.1.** For both dimensions
[the projection](Geometry/Geometry/StrictSlotProducts.lean) goes to the
full subcategory of base charts in the given strict three-category.
At a base chart the fibre is the categorical product of chains in the
open intervals of the lattices of lower sets of the slot orders.
[Restriction](Geometry/Geometry/SlotCutRestriction.lean) takes inverse
images along the event inclusions and discards the two extreme cuts.
Coincident cuts give one element of a set. An empty slot has only the
empty chain. The restriction formula holds for every arrow of the base.

**Events internal to a slot.** [The slot cell](Geometry/Geometry/IntrinsicSlotEvents.lean)
has its own order of events. The isomorphism with the induced order
inside the entire arrow commutes with passage to subslots.
[The two chart isomorphisms](Geometry/Geometry/StrictSlotEvents.lean)
use these internal orders in every fibre. A prescribed map of the base
charts lifts uniquely precisely when the finer slots contain all the
nontrivial inverse images of the coarse cuts. This includes slots
without top events.

### Histories of internal cells (§§2–3)

`StrictGlobeReading` identifies the internal cells of the second and
third stages with the corresponding based globe labels. The object
index is retained even for empty paths. `StrictTypedReadings` proves
surjectivity of realization of legal paths and equality exactly up to
the indicated exchanges at a fixed source. `StrictHistoryOrders`
uses these same internal cells for the bijection from monotone
numberings to histories, the adjacent exchange test and the order
isomorphism from based top factorizations to ideal chains.

In [InternalCompositionAxes](WeakUnits/InternalCompositionAxes.lean)
each composition is evaluated in the enriched category or inside a
hom object. The induced triangle of the strict nerve gives the
corresponding product of histories on each of the three axes.
[StrictOrderSums](Geometry/Geometry/StrictOrderSums.lean) proves
Lemma 3.3 as a disjoint sum of finite partial orders for the two
lower products. The inclusions are the registered occurrence maps.
`product_coherence` verifies compatibility for arbitrary presentations
of both factors, including iterated substitutions.

[StrictTopComparison](WeakUnits/StrictTopComparison.lean)
characterizes top composition by matching based endpoints and
concatenation, in both directions. The terms in
[StrictFactorOrder](Geometry/Geometry/StrictFactorOrder.lean)
are lists of internal three-cells. Their product is formed inside
the iterated enrichment. The proof lifts each splitting with its
actual object endpoints, identifies refinement with common-history
refinement and proves that the singleton decomposition maps to
the empty chain.

**Numbering from a given history.** The independent
[statement](ReplacementsChallenge.lean) of `factor_order` takes the
class of each nonempty consecutive block under square exchanges.
[SquareFactorClasses](WeakUnits/SquareFactorClasses.lean) and [SquareOrbitModel](WeakUnits/SquareOrbitModel.lean) describe positive factorizations by these lists of
classes. [OrbitOccurrenceOrder](WeakUnits/OrbitOccurrenceOrder.lean) and [OrbitFlags](WeakUnits/OrbitFlags.lean) show that the order used to read the
histories gives precisely the proper nonempty ideals at the cuts.
[SquareFactorOrder](WeakUnits/SquareFactorOrder.lean) proves both bijections together, including exchange at a
specified position, the one-factor case and refinement.

For any composable history, [ComposableOrbits](WeakUnits/ComposableOrbits.lean) and [RealizeOrbitLists](WeakUnits/RealizeOrbitLists.lean) recover the list of
actual composable three-arrows uniquely. [IntrinsicSquareClasses](WeakUnits/IntrinsicSquareClasses.lean) and [SquareClassesInStrictTowers](WeakUnits/SquareClassesInStrictTowers.lean) do this
inside the given free strict three-category. [DirectHistoryCuts](WeakUnits/DirectHistoryCuts.lean) computes the chain
from one history by taking the event sets of successive prefixes.
In [ChosenHistoryOrder](WeakUnits/ChosenHistoryOrder.lean) the initial numbering can come from any chosen history.
The empty word represents precisely an identity.

[StrictIdentityDetection](WeakUnits/StrictIdentityDetection.lean)
identifies a zero event count with the actual enriched identity on
the source two-cell. The type of nonidentity strings in
[IntrinsicTopStrings](WeakUnits/IntrinsicTopStrings.lean) uses only
that identity and strict top composition. For an arrow of dimension
three [IntrinsicTopDecomposition](Geometry/Geometry/IntrinsicTopDecomposition.lean)
gives the bijection with chains of proper nonempty ideals, including
the empty chain. Every string has at most as many factors as events.

[WrittenAntichains](WeakUnits/WrittenAntichains.lean) reads a two-cell in that enlarged alphabet by a cube.
The holes carry the extra letters. Setting their bits to zero gives
the initial two-cell, and flipping them in the prescribed order
gives the named steps. [ReadDiscreteArrows](WeakUnits/ReadDiscreteArrows.lean) identifies such a reading with a
representative of the expanded arrow. [AntichainBijection](WeakUnits/AntichainBijection.lean) proves that two readings
give the same diagram exactly when the starting cells coincide and
the unnamed steps differ by square exchanges. A composable script
using each name once has a unique diagram precisely when its order
is discrete. [AntichainComposition](WeakUnits/AntichainComposition.lean) realizes both lower products by packing scripts,
including empty scripts. [TypedAntichainScripts](WeakUnits/TypedAntichainScripts.lean) recovers the unique enlarged globe
of a discrete history at the actual boundary in the free tower.

[StrictAntichainCells](Geometry/Geometry/StrictAntichainCells.lean)
gives a bijection from the two-cells of the enlarged plane to the
internal three-cells whose occurrence order is an antichain. It
retains the endpoints, including at empty paths. Both lower
products preserve and reflect independence of the two factors.
[InternalDiscreteLetters](WeakUnits/InternalDiscreteLetters.lean)
evaluates each old letter as the identity on the corresponding
two-generator and each new letter as the given three-generator.

[StrictLowerComparison](WeakUnits/StrictLowerComparison.lean)
recovers the object and path matching tests from the internal
boundaries. For both lower products,
[StrictDiscretePlane](Geometry/Geometry/StrictDiscretePlane.lean)
proves that three antichain cells form a composite precisely when
their planar labels form the corresponding triangle in the free
positive plane. The theorem includes the universal properties for
the graph and the enlarged set of letters.

[StrictPlaneGenerators](WeakUnits/StrictPlaneGenerators.lean)
and [StrictPlaneVertices](WeakUnits/StrictPlaneVertices.lean)
realize the same presentation among strict two-categories enriched
in categories. The free extension properties quantify over strict
two-functors into any strict two-category. The resulting internal
two-cells are in bijection with the actual three-cells with unordered
events. [EnrichedAntichainPlane](Geometry/Geometry/EnrichedAntichainPlane.lean)
proves that this bijection identifies the two pairs of composition
graphs, as well as both sorts of generators.

**Computing the occurrence map from a history (§3).** In
[ProductsChallenge](ProductsChallenge.lean) the inputs use named
occurrences in one-hole contexts. First run the left input beside the
initial right cell. Then run the right input beside the final left cell.
The forced order over all histories reached by square exchanges is the
disjoint sum. An empty input contributes no events. An unmarked exchange
between two readings determines a unique invertible change of names.

[ProductBoundary](WeakUnits/ProductBoundary.lean) computes the two boundaries and [ProductContexts](WeakUnits/ProductContexts.lean) inserts an idle cell.
[PackedProducts](WeakUnits/PackedProducts.lean) identifies the resulting script, [ProductNamesOrder](WeakUnits/ProductNamesOrder.lean) reads the allowed exchanges,
and [ScriptProductOrder](WeakUnits/ScriptProductOrder.lean) proves the formula and its compatibility with renaming.
[ScriptIdentification](WeakUnits/ScriptIdentification.lean) proves uniqueness. [ScriptChanges](WeakUnits/ScriptChanges.lean) and [IntrinsicProductScripts](WeakUnits/IntrinsicProductScripts.lean) show that for any two
presentations of the inputs, the map read by the squares is exactly
the composite of their two renamings with the intrinsic occurrence map.

### Active subdivisions and contraction of top strings (§4)

**Tracing an event through the comparison.**
[RegisteredProduct](WeakUnits/RegisteredProduct.lean) identifies the map
on histories with the map detected by all simultaneous cuts.
[GlobalSlotNames](WeakUnits/GlobalSlotNames.lean) constructs a product
expression for each planar label and for every local restriction.
The tag of an event is independent of these expressions.
[OccurrenceSlots](Geometry/Geometry/OccurrenceSlots.lean) gives an order
isomorphism from the dependent sum of the visited event posets and proves
that the embeddings compose along refinements.

For an arbitrary tower of free extensions, [UniversalRanks](Geometry/Geometry/UniversalRanks.lean)
computes the object of the Grothendieck construction in Lemma 4.1.
Each slot carries a monotone surjection to a finite ordinal.
[UniversalRankMaps](Geometry/Geometry/UniversalRankMaps.lean) tests an
individual map of Θ₃ against these ranks. For every visited pair of slots
the finer blocks map monotonically to the coarse blocks. Their image is
exactly the set of coarse blocks meeting the finer slot.
[SurvivingBlocks](Geometry/Geometry/SurvivingBlocks.lean) counts the
finer blocks below each cut, including the cases of empty slots and
stationary cuts. [BlockFunctoriality](Geometry/Geometry/BlockFunctoriality.lean)
proves the composition formulas for both the block assignment and the top
ordinal map.

[Regions](WeakUnits/Regions.lean) separates labelled occurrences in a
product, including repeated generators. Its proof tests all simultaneous
prefix and suffix factorizations. The [comparison](WeakUnits/CutComparison.lean)
recovers a positive interval label from these cuts. The theorem
[Scale.ordinal](WeakUnits/SlotOrdinals.lean) characterizes an active map
by the cuts it sends to the finer slot. The map is unique, respects
further restriction, and can repeat vertices. For any prescribed diagram
of slots with compatible event identifications, [FamilyMaps](WeakUnits/FamilyMaps.lean)
identifies the order of strings and these maps with the Grothendieck
construction of the corresponding flags.

[WreathNerve](WeakUnits/WreathNerve.lean) constructs restriction along
arbitrary wreath maps. The [two-level](WeakUnits/Skeleton.lean) and
[three-level](WeakUnits/ExteriorBase.lean) contractions commute with
active maps. [GridUnique](WeakUnits/GridUnique.lean) proves uniqueness of
active refinement at the two lower levels.

[PlanarFibre.iso](WeakUnits/PlanarFibre.lean) and
[SpatialFibre.iso](WeakUnits/SpatialFibre.lean) give the isomorphisms of
Lemma 4.1 for the two concrete nerves over legal walks. The objects on
the left retain the shape, the label, nondegeneracy and the equation on
the top globe. The relation is existence of an active map restricting to
the given label. Each such map is unique. The proofs reconstruct the
shape maps from the restricted cuts, including repeated top vertices.

[PuncturedBundle](WeakUnits/PuncturedBundle.lean) removes the initial
object and identifies the exceptional fibre with nonempty chains of
proper ideals. The comparison cylinder gives cone extension for the
total nerve when the join admits cone extension. [MaximalBase](WeakUnits/MaximalBase.lean)
constructs the finest horizontal subdivision by nesting vertical cuts.
[DiscretePlane](WeakUnits/DiscretePlane.lean) identifies the indecomposable
nonstationary antichains. [FlatBases](WeakUnits/FlatBases.lean) raises and
flattens actual bases, including their active maps. These proofs yield
[plane_cones](WeakUnits/PlaneCones.lean) and
[spatial_cones](WeakUnits/SpatialCones.lean) without hypotheses on the
subdivisions. They give the parametrized Kan test used in §5.

[JoinHomotopyType](WeakUnits/JoinHomotopyType.lean) proves the weak
equivalence of nerves **without** a contraction hypothesis on either
factor. On the exceptional fibre the comparison is the left inclusion.
It sends each ordinary fibre to its base vertex. The comparison cylinder
retracts by a simplicial homotopy onto the categorical join. The other
leg induces an equivalence on spaces of maps into every Kan complex.

[JoinChallenge](JoinChallenge.lean) gives the general comparison with
no auxiliary objects. Over a finite poset take a diagram of preorders
with least elements, together with compatible maps from a fixed
preorder. In [PuncturedDiagram](WeakUnits/PuncturedDiagram.lean) the total category includes this exceptional
fibre on the left. Forget each point in an ordinary fibre, retaining
its base object. The resulting map to the join induces a homotopy
equivalence of function complexes into every Kan complex ([PuncturedJoin](WeakUnits/PuncturedJoin.lean)).
The transitions may move the least elements.

[JoinFromSlots](WeakUnits/JoinFromSlots.lean) and [DirectJoinComparisons](WeakUnits/DirectJoinComparisons.lean) identify the comparison on slot partitions and on the
proper subdivisions of two- and three-arrows. This is an equality of
maps. [DirectJoinFunctor](Geometry/Geometry/DirectJoinFunctor.lean) and [FreeTowerJoin](Geometry/Geometry/FreeTowerJoin.lean) lift the calculation to the collapse functors.
[JoinedPresentations](Geometry/Geometry/JoinedPresentations.lean) and [StrictJoinPresentations](Geometry/Geometry/StrictJoinPresentations.lean) retain the left summand while replacing the right
one by the actual punctured base category.

[SimplicialJoin](WeakUnits/SimplicialJoin.lean) defines the join using
the initial and final segments of each finite ordinal. Either segment
can be empty. [JoinAssembly](WeakUnits/JoinAssembly.lean) identifies
this simplicial set with the nerve of the categorical join by an
isomorphism. For Lemma 4.2, [planar_join and spatial_join](WeakUnits/SubdivisionJoin.lean)
apply the comparison to the actual proper fibres of the two nerves.
The empty-factor formulas are simplicial isomorphisms.

[SmallKanReplacement](WeakUnits/SmallKanReplacement.lean) models a
homotopy type by functorial Kan replacement. Its unit induces a trivial
fibration of mapping spaces into every Kan target. The comparison in
Lemma 4.2 induces a simplicial homotopy equivalence of these models.
For Proposition 4.3 the [three contractibility theorems](WeakUnits/SubdivisionTypes.lean)
give fillers against every monomorphism in the Kan model of the proper
nerve of a nongenerating arrow.

[Subdivisions](Geometry/Geometry/Subdivisions.lean) proves Lemma 4.2 and
Proposition 4.3 for the geometric realization of the original nerves.
It constructs continuous homotopy equivalences with the realization of
the simplicial join in dimensions two and three, homeomorphisms for
empty factors and instances of `ContractibleSpace` in all three dimensions.
The forward map is induced by the specified comparison.

[Transfer](Geometry/Geometry/Transfer.lean) gives the general implication
from the mapping-space test to an actual homotopy equivalence of
realizations. [Kan](Geometry/Geometry/Kan.lean) uses Mathlib's pushout
product theorem. [SingularKan](Geometry/Geometry/SingularKan.lean)
extends singular horns by a continuous retraction, gluing on their
common faces. [RealizeCylinder](Geometry/Geometry/RealizeCylinder.lean)
turns simplicial homotopies into topological ones. The proof uses
the ordered triangulation of a simplex times an interval, including
degenerate simplices and both endpoints. [PrismTopology](Geometry/Geometry/PrismTopology.lean)
descends the resulting continuous maps using a compact quotient.

[Ordered partitions](WeakUnits/PartitionTheorems.lean) recover the
slot description of Lemma 4.1. A block labelling is a surjection onto
a finite ordinal, monotone along precedence. Its initial segments give
all the cuts, including the empty and full ideals. Refinement amounts
to a monotone surjection of block indices. On restriction to a smaller
slot the [surviving indices](WeakUnits/SurvivingBlocks.lean) are exactly
the blocks meeting that slot, in their original order.
[ComputadPartitions](WeakUnits/ComputadPartitions.lean) proves in both
dimensions that a specified Θ map is active and preserves the labelling
if and only if its components count completed fine blocks over the
corresponding base refinement.

[ActivePresentations](Geometry/Geometry/ActivePresentations.lean) keeps
the Θ maps as morphisms. Rigidity gives an inverse to the functor to the
refinement preorder, also on the full subcategory of proper subdivisions.
[GeometricPartitions](Geometry/Geometry/GeometricPartitions.lean)
identifies the two active categories with Mathlib Grothendieck
constructions on the ordered partition diagrams. The two functors
compose to the identities, and the projection recovers the erased base.
[SubdivisionCategories](Geometry/Geometry/SubdivisionCategories.lean)
shows that the collapse to Mathlib's categorical join induces a
homotopy equivalence of classifying spaces. Its proof identifies the
forward map using [naturality of the nerve](Geometry/Geometry/ThinCategories.lean).
For nongenerators the classifying spaces of the proper active categories
are contractible in dimensions one through three.

#### Changing the free presentation (§§4–5)

[FreeTower](WeakUnits/FreeTower.lean) starts from the three free
extensions specified by their universal properties on Θ₄. It constructs
one computad and three natural isomorphisms commuting with all the
inclusions and carrying each generator to the specified cell.
[RestrictedPresentation](WeakUnits/RestrictedPresentation.lean) tracks
the old subobject and each generator through the truncation counit.
[FreeArrows](WeakUnits/FreeArrows.lean) tests whether an arrow of the
given degree lies outside the previous skeleton and outside the list
of generators. [NoGeneratorCuts](WeakUnits/NoGeneratorCuts.lean)
proves that a genuine arrow admits a proper subdivision exactly when
it is a nongenerator.

[CellDimension](WeakUnits/CellDimension.lean) gives the least dimension
of a globe through which a cell factors. For the free nerves,
[DimensionPreserving](WeakUnits/DimensionPreserving.lean) and
[FreeDimensions](WeakUnits/FreeDimensions.lean) identify the test on
inert globes with nondegeneracy. Every globular composite then retains
its dimension. [PrincipalReduction](WeakUnits/PrincipalReduction.lean)
gives the unique collapse of every label and identifies the same
collapse for maps into any such presentation. [FreeCollapseTest](WeakUnits/FreeCollapseTest.lean)
proves the version of Lemma 5.2 in the independent computad statement,
including all three stages on the common ambient site.
Its quotient test describes the maps out of every split quotient on Θₙ.
They are precisely the labellings that lower the dimension of each
specified generating globe. The test applies to every strict Segal target.
[Lifts of surviving generators](WeakUnits/ConnectedGeneratorLifts.lean)
are connected by the side identifications. This makes the descended core
well defined. [CollapseDescent](WeakUnits/CollapseDescent.lean) proves
unique descent by induction on the dimension of the remaining cells.
[StrictMulticoequalizer](Geometry/Geometry/StrictMulticoequalizer.lean)
presents the relations as a Mathlib colimit in the full subcategory of
strict Segal presheaves. The two maps for each relation represent the
generator and the identity on an immediate side. The
[three instances](Geometry/Geometry/FreeGeneratorQuotients.lean) retain
the principal arrow and the uniqueness of the reduced presentation.

[ElementaryDeletion](WeakUnits/ElementaryDeletion.lean) removes one maximal
generator at a time. Each step lowers its dimension by one, identifies
its two immediate sides and preserves the other generators as embedded
globes. A specified collapsed maximal generator can be chosen first.
[DeletionUniqueness](WeakUnits/DeletionUniqueness.lean) proves that all
complete deletion sequences give the same quotient, label and length.
The length is the difference of the two column weights. For two distinct
maximal generators, the two orders of deletion give a
[pushout square](Geometry/Geometry/DeletionPushout.lean) both in the
category of shapes and after embedding in strict Segal presheaves.

In [FreeFibreCategories](Geometry/Geometry/FreeFibreCategories.lean)
objects correspond bijectively to dimension-preserving labellings
with the prescribed principal cell. The globe is initial. Its deletion
leaves an empty category for generators and a category with contractible
classifying space for genuine composites.
[UniversalSubdivisions](Geometry/Geometry/UniversalSubdivisions.lean)
gives the Grothendieck construction and the map to the categorical join
for these arbitrary free models. The isomorphism to the concrete nerve
acts identically on shapes and shape maps.

#### The base category and its projection (Lemmas 4.1–4.2)

[ComputadBases](WeakUnits/ComputadBases.lean) recognizes a base
presentation from its shape. Each top string has length zero or one.
[FreeBases](WeakUnits/FreeBases.lean) identifies the full subcategory
of these objects with the base of the slot diagram, and does the same
after deleting the initial globe. [FreeFolds](WeakUnits/FreeFolds.lean)
shows that each slot of length n contracts to length min(n, 1).
A surviving factor is labelled by the total composite of the string.
This characterizes the new presentation uniquely.
[FreeBlockMaps](WeakUnits/FreeBlockMaps.lean) gives the formula for a
specified Θ map in arbitrary free models.

[BaseAdjunction](Geometry/Geometry/BaseAdjunction.lean) makes this
contraction right adjoint to inclusion. It restricts to the identity
on the full subcategory. [FlagDiagrams](Geometry/Geometry/FlagDiagrams.lean)
gives a natural isomorphism between the diagram of ordered partitions
and the products of flags of proper nonempty slot ideals.
[IntrinsicBases](Geometry/Geometry/IntrinsicBases.lean) gives the
isomorphism of Lemma 4.1 over this full subcategory. Its
[projection](Geometry/Geometry/SlotwiseProjection.lean) agrees with
composition slot by slot. For Lemma 4.2 the target is the Mathlib
categorical join with the punctured full subcategory on the right.
The specific collapse functor induces a homotopy equivalence on
classifying spaces.

#### All arrows in the ambient category (Proposition 4.3)

Fix the final strict Θ₄ nerve T of a [free tower](WeakUnits/FreeTower.lean).
[AmbientCoverage](WeakUnits/AmbientCoverage.lean) covers its top sections
by objects and genuine arrows of dimensions one, two and three.
[FreeDegrees](WeakUnits/FreeDegrees.lean) distinguishes the four cases by
least dimension and identifies this dimension with the height of every
presentation of the given section. The arrows at each level embed
injectively. [FreeAmbient](WeakUnits/FreeAmbient.lean) gives isomorphisms
on the entire categories and on their proper parts. Two facts enter the
proof. A reduced presentation of a raised section has a
[lower shape](WeakUnits/RaisedFibres.lean). Every skeleton inclusion
[uniquely lifts active extensions](WeakUnits/FreeEmbeddings.lean).

[AmbientCategories](Geometry/Geometry/AmbientCategories.lean)
works directly with maps into T. The unique globular presentation is
initial even when the top section is degenerate. The proper category
is empty precisely for vertices and the specified generators. In all
other cases its classifying space is contractible.
[OperatorsInFour](Geometry/Geometry/OperatorsInFour.lean) computes
the Θ maps of the comparison functors. [AmbientPartitions](Geometry/Geometry/AmbientPartitions.lean)
identifies the two Grothendieck projections and the corresponding
functors from the proper categories to the joins for genuine plane
and volume arrows.

[FreeSubdivisionTest](WeakUnits/FreeSubdivisionTest.lean) proves the
independent statement for every choice of the free extensions. It
specifies the presentations by preservation of generator dimensions,
the morphisms by active operators and the weak equivalence by testing
the nerve against all Kan complexes.

[StrictSplitShapes](WeakUnits/StrictSplitShapes.lean)
and [StrictCollapseDescent](WeakUnits/StrictCollapseDescent.lean)
describe the factorization in Lemma 5.2 by a split strict functor
between shapes followed by a labelling preserving dimensions.
[StrictCollapseCategory](Geometry/Geometry/StrictCollapseCategory.lean)
allows arbitrary first maps and shows that a factorization is
initial exactly when its first map splits. The reduction of a map
to any other dimension-preserving presentation has the same
projection.

[ProjectionTestTheorem](WeakUnits/ProjectionTestTheorem.lean) compares
factorizations for any presheaf on Θₙ and its pullback to Θₙ₊₁. It
recovers the shape, both maps and both equations of a morphism.
[ReducedTestIsomorphism](Geometry/Geometry/ReducedTestIsomorphism.lean)
gives a strict isomorphism of categories. For a free computad,
[FourDimensionalCollapse](WeakUnits/FourDimensionalCollapse.lean)
uses preservation of dimension to identify the reduced labels and
the initial factorization. For every test on Θ₄ its collapse is the
projection to Θ₃ followed by the inclusion of the decoded strict
collapse. [AmbientCollapseTheorem](Geometry/Geometry/AmbientCollapseTheorem.lean)
identifies the corresponding initial objects for the strict and
ambient categories, allowing arbitrary first legs.

### Pasting (Theorem 1.3 and §5)

The boundary sieve of a lower globe has a strict nerve model.
`GlobeFaces.equalizer` identifies its sections with those on which
the next two faces agree. Separation in the restricted representable
then gives `strict_rim`. The change from a lower site to the raised
site transports the full disk and its boundary, including their
action on every test shape.

In `Tests.Shell`, strict functors out of a boundary correspond to pairs
of strict functors agreeing on the common rim. The proof constructs a
functor from any such pair, proves uniqueness, and identifies composition
with the two face inclusions. The boundary of the point is initial.

The four objects in `StrictBoundaryObjects` live in strict
three-categories. Starting at the initial object, the squares
`Boundaries.first`, `second`, and `third` present each successive
boundary as two copies of a disk glued along their entire common
boundary. These are pushouts in the category of strict
three-categories.

For a family of prescribed generator faces, `unique_assignment`
constructs the unique family of strict functors on the whole
boundaries. `StrictGlobeColimit` replaces the two relations per
generator by one relation on its entire boundary and proves that
the free skeleton is the colimit of this diagram.

The functor `Boundaries.nerve` sends the strict boundary inclusion
and the generator labels to the two maps in the presheaf span.
The coordinate changes commute with all three arrows, including
the map to the old skeleton. The coproduct of the inclusions is
monic for any index set.

The source of `Boundaries.comparison` is the pushout of strict
nerves along the coproduct of strict boundary inclusions. The map
restricts to the given lower nerve and every generator. The result
includes the Segal equivalence, monomorphism, and lifting tests in
all three localized models, and is unchanged for any choice of
pushout. Mapping into an injectively fibrant target gives the
fibrant pullback square in `Boundaries.homotopy`.

#### The two indexing categories of §5

For a positive-dimensional nongenerator, [StrictPairSquare](Geometry/Geometry/StrictPairSquare.lean) gives a single
theorem, `StrictComputad.punctured_pair`, for the ordinary colimits
and the homotopy pushout. The cases are paths, two-dimensional
pasting diagrams and three-dimensional pasting diagrams. The hypotheses
on the arrow are just positive dimension and exclusion of generators.
[StrictCompositeStrata](WeakUnits/StrictCompositeStrata.lean) identifies its stratum. [StrictPairCharts](Geometry/Geometry/StrictPairCharts.lean) compares its strict presentations
with the nondegenerate labels in that stratum, including the inclusions
of the lower-dimensional sites.

* **Ordinary colimits.** The index includes the principal globe.
  Every section in a new chart has a split reduction. [CanonicalPresentation](WeakUnits/CanonicalPresentation.lean)
  factors its arrows through this reduction, and [FinalPresentations](Geometry/Geometry/FinalPresentations.lean) proves finality
  by constructing an initial object in each comma category. [WeightedOrdinaryColimits](Geometry/Geometry/WeightedOrdinaryColimits.lean)
  identifies the two colimits with the proper part and the total
  presheaf of the local pair. The map is monic and [WeightedComplement](Geometry/Geometry/WeightedComplement.lean) computes
  the full complement, including the degenerate sections. [UnfoldColimit](WeakUnits/UnfoldColimit.lean)
  gives the isomorphism with the separated attachment.
* **Homotopy colimits.** The index omits the globe. [PuncturedIndex](Geometry/Geometry/PuncturedIndex.lean) identifies
  its nerve, charts and refinements and compares both augmentations
  to the ordinary cocones. In [PuncturedFrames](WeakUnits/PuncturedFrames.lean) a simplex is a chain of
  refinements and a section of the first chart. Restriction to the
  proper sieve gives [PuncturedBoundary](WeakUnits/PuncturedBoundary.lean). The mapping spaces out of these two bars
  are the coherent cones of [PuncturedCoherentCones](WeakUnits/PuncturedCoherentCones.lean). The restriction map passes the
  Segal lifting test by [PuncturedSegal](WeakUnits/PuncturedSegal.lean).
* **The square.** After attaching the full bar along the proper bar,
  [PuncturedPushout](WeakUnits/PuncturedPushout.lean) gives a pushout over the ordinary boundary. Each old fibre
  is a point. Each new fibre is the nerve of its active
  factorizations by [PuncturedFibres](WeakUnits/PuncturedFibres.lean), including the case where the reduction
  is the globe and the whole punctured order occurs. [PuncturedHomotopyPushout](Geometry/Geometry/PuncturedHomotopyPushout.lean) proves
  the derived pushout by comparison with that model. [PuncturedCofibrations](Geometry/Geometry/PuncturedCofibrations.lean) deduces
  the lower Segal trivial cofibration. [PuncturedPairTheorem](Geometry/Geometry/PuncturedPairTheorem.lean) combines the two
  computations using the same arrows in both rows.

[StandardFamilySquare](Geometry/Geometry/StandardFamilySquare.lean) gives the standard coproduct square. [WeightedPushouts](Geometry/Geometry/WeightedPushouts.lean) applies it
simultaneously at each weight, and [FreeWeightFiltrations](Geometry/Geometry/FreeWeightFiltrations.lean) supplies the three
exhaustive filtrations for the free computad.

[StrictNerveTheorem](Geometry/Geometry/StrictNerveTheorem.lean)
gives Theorem 1.3 for the three strict attachments at once. A
positive free two-skeleton and full parallel sides suffice. The
theorem allows every solution of the free third-stage problem.
[The comparison](Geometry/Geometry/NerveAmalgamation.lean) uses
the coproducts of the nerves of the strict boundary categories
and of the strict disks.

[Geometry.theorem_1_3](Geometry/Geometry/GeometricPasting.lean)
applies to every choice of the three pushouts on Θ₄. Realizing
restriction between mapping simplicial sets into any Segal fibrant
target gives a strong deformation onto a section over the base.
[UniversalDeformation](Geometry/Geometry/UniversalDeformation.lean)
pulls this deformation back along any continuous map. The same
attaching morphism induces homotopy equivalences of the realized
values at all shapes after Segal and complete Segal replacement.

The library result [Computad.pasting](WeakUnits/PastingTheorem.lean)
applies to a graph of objects and edges, positive planar generators and
three-generators with full parallel sides. All three
[comparisons](WeakUnits/NerveSteps.lean) between consecutive skeletons
are monic. On mapping simplicial sets into an injectively fibrant Segal
target each restriction is a trivial fibration. It has a section and a
[contraction](WeakUnits/TrivialFibrations.lean) over its codomain fixing
the image of the section. This theorem is checked in the library audit.
The independent statement [ComputadChallenge](ComputadChallenge.lean)
specifies each new strict nerve by its universal property against
every strict Segal presheaf. The source of the monomorphism consists,
at each shape, of the old sections and the restrictions of the generators.
A restriction belongs to the old part exactly for a nonactive arrow.
A new section determines both the generator and the active arrow.
These are precisely the identifications in the pushout. The lifting
test uses arbitrary simplicial parameter inclusions and local targets.
The other selections in this part test the path case, the Θ sites
and boundaries, the collapse laws and proper parts separately.

[StrictSegalRaise](WeakUnits/StrictSegalRaise.lean) proves the full
strict Segal condition after insertion of a new identity dimension.
[FreeStrictExtension](WeakUnits/FreeStrictExtension.lean) proves
existence and uniqueness of maps from the extensions. The comparison
between any two models of the universal property is an isomorphism.
[RebaseNerveStep](WeakUnits/RebaseNerveStep.lean) and
[TransportPastingData](WeakUnits/TransportPastingData.lean) allow
each extension to start at any previous model.

The condition on a three-generator is internal to the lower nerve.
A side must contain a box. In every horizontal three-column
decomposition, if the middle column lies in the one-skeleton, it
must already lie in the zero-skeleton. In
[BypassHistory](WeakUnits/BypassHistory.lean), the position of an
untouched input wire determines compatible left and right histories.
[FullBypass](WeakUnits/FullBypass.lean) proves the converse by
following an identity factor through a tensor product.
[NerveFullness](WeakUnits/NerveFullness.lean) proves equivalence
with the internal test for **every** representative history.
[IntrinsicPaths](WeakUnits/IntrinsicPaths.lean) and
[IntrinsicVolumes](WeakUnits/IntrinsicVolumes.lean) realize arbitrary
admissible sides. [IntrinsicPasting](WeakUnits/IntrinsicPasting.lean)
combines the three steps.

The site theorem [theta_coordinates](WeakUnits/ThetaSpecification.lean)
specifies every finite Θ category by the coordinates for the wreath
product. It includes the support and collapse laws at every level.
[GlobeFaces](WeakUnits/GlobeFaces.lean) and
[AllFaces](WeakUnits/AllFaces.lean) give the two face inclusions.
[BoundaryUnion](WeakUnits/BoundaryUnion.lean) proves the pushout,
and [BoundaryValues](WeakUnits/BoundaryValues.lean) identifies maps
out of it with compatible pairs.

#### One-dimensional argument

[Pasting.Graph.pasting_mapping](WeakUnits/PastingDiagram.lean) treats
arbitrary directed multigraphs. The source is obtained by attaching a
generating interval for each edge to the vertices. The target is the
[nerve of walks](WeakUnits/PastingNerve.lean), including repeated cuts.
For a simplicial space lifting against spine tests and vertical strong
deformation retracts paired with horizontal inclusions, restriction of
mapping spaces lifts against every vertical subobject inclusion.
[Attachments](WeakUnits/Pasting.lean) and [lifting](WeakUnits/PastingLifting.lean)
prove the filtration and cancellation arguments.

[Theta.pasting_one](WeakUnits/ThetaPasting.lean) gives the corresponding
horizontal test on Θ₄, modeling the nerve by pullback along the outer
projection. [Wreath products](WeakUnits/Theta.lean), the
[collapse adjunction](WeakUnits/ThetaAdjunction.lean) and the
[left Kan extension](WeakUnits/ThetaKan.lean) are constructed explicitly.

#### Principal arrows and the weight filtration on Θₙ

[Generators.pasting](WeakUnits/PastingCriterion.lean) proves a conditional
form of the argument for all n. It gives a pushout inside a prescribed
presheaf X and an extension against all vertical parameter inclusions.
The following steps explain which geometry enters the theorem.

1. [Active and inert maps](WeakUnits/ThetaSupportWreath.lean) give the least
   embedded support on every Θₙ. [Proper parts](WeakUnits/ProperParts.lean)
   attaches smaller supports in increasing size. The independent test
   [Support.proper_test](WeakUnits/ProperTest.lean) describes the core by
   factorization through embedded globes and the proper part by failure
   of activity. It uses Segal and deformation retract lifting.
   [Geometry.lemma_5_1](Geometry/Geometry/ProperRestriction.lean)
   gives the simultaneous extension result for realized mapping spaces,
   label spaces and evaluation at the shape. It includes all topological
   changes of base and the contractibility of the strict extension fibres.
   A [second proof of Lemma 5.1](WeakUnits/ProperBarTheorem.lean) follows
   the two homotopy colimits in the paper. For each section, the
   [fibre of the category of elements](Geometry/Geometry/ProperFaceElements.lean)
   has an initial object given by the least support. This contracts both
   augmentations objectwise. [Mapping out](WeakUnits/FaceCoherentCones.lean)
   identifies the first-vertex replacement with the Bousfield–Kan limit
   of the mapping complexes by an explicit simplicial isomorphism.
   Replacing each face by its core therefore gives a trivial fibration
   on mapping spaces into a Segal fibrant target.
   [YonedaFaceColimit](Geometry/Geometry/YonedaFaceColimit.lean) constructs
   the ordinary colimits and their induced map. The
   [full-site theorem](Geometry/Geometry/ProperFaceTheorem.lean) uses the
   actual inclusion of the subfunctor of sections supported on proper faces.
2. [Collapse.decompose and Collapse.unique](WeakUnits/ThetaCollapse.lean)
   give a unique nondegenerate reduction along a split epimorphism for
   every set-valued presheaf on a site satisfying the collapse laws.
   [thetaClosed](WeakUnits/ThetaCollapseDrop.lean) proves these laws for
   the iterated wreath categories. [same_collapse](WeakUnits/Presentation.lean)
   proves compatibility with a labelling preserving nondegeneracy.
   [theta_preserves](WeakUnits/ThetaCollapseCells.lean) reduces this last
   test to globular inputs. [Nondegenerate maps](WeakUnits/ThetaCollapseMaps.lean)
   are monic and reflect activity. For the actual word models the
   [positive panel test](WeakUnits/PositivePanels.lean) and
   [three-level criterion](WeakUnits/ExteriorPositive.lean) identify
   nondegenerate labels. [ComputadNerve](WeakUnits/ComputadNerve.lean)
   proves preservation in dimensions two and three with arbitrary
   object incidence. [BasedPrincipal](WeakUnits/BasedPrincipal.lean)
   lifts a subdivision over the fixed endpoints of a legal path.
3. The [top globe](WeakUnits/ThetaTop.lean) selects the
   [principal arrow](WeakUnits/Total.lean). Active maps onto a globe
   split. [Generator attachment](WeakUnits/ThetaGenerators.lean)
   proves the pushout without requiring distinct boundary values.
   [Principal](WeakUnits/Principal.lean) reduces the weight estimate to
   proper inert restrictions of nondegenerate sections.
4. [Slot diagrams](WeakUnits/JoinSlots.lean) restrict cuts along the
   ancestors of slots. [JoinRanks](WeakUnits/JoinRanks.lean) gives a
   bounded inverse rank and a cone extension test for the relevant
   punctured diagrams, including two successive levels of slots. The
   test uses maps of nerves into Kan targets with parameters.
   [PresentationDescent](WeakUnits/PresentationDescent.lean) handles both
   kinds of fibres of the factorization diagram. In the nonglobular case
   there is a least presentation. In the globular case the whole diagram
   occurs. [ChartDescent](WeakUnits/ChartDescent.lean) constructs compatible
   extensions by rank and then evaluates at a common cone vertex.
5. [GradedPasting](WeakUnits/GradedPasting.lean) separates the arrows of
   equal weight. [Weight](WeakUnits/Weight.lean) takes three sequential
   unions to exhaust the lexicographic order.

The application to legal walks is [paste₂](WeakUnits/PlanarPasting.lean)
on Θ₂ and [paste₃](WeakUnits/SpatialPasting.lean) on Θ₃. Both use the
monic union of the zero highest-count locus with all generator globes.
[ComputadWeight](WeakUnits/ComputadWeight.lean) proves strict decrease
for every proper inert restriction. [CountPositions](WeakUnits/CountPositions.lean)
detects the top dimension on nondegenerate labels and
[Classifiers](WeakUnits/Classifiers.lean) gives the generator maps.
The classification, inverse ranks and contraction tests above discharge
the subdivision hypotheses of [Weights.fibre_test](WeakUnits/NerveGrade.lean).

#### From the lower skeleton to Θ₄

The [typed path nerve](WeakUnits/WordNerve.lean) has the
[actual cut fibres](WeakUnits/WordFibre.lean) of legal words.
[EmptyStrings](WeakUnits/EmptyStrings.lean), [PlaneLower](WeakUnits/PlaneLower.lean)
and [SpaceLower](WeakUnits/SpaceLower.lean) identify each zero-count
subobject with the nerve of the previous skeleton by a natural
isomorphism. Pullback along collapse carries these steps to Θ₄.
[CoreReduction](WeakUnits/CoreReduction.lean) and
[LiftAttachment](WeakUnits/LiftAttachment.lean) prove the required
compatibilities. [NervePushout](WeakUnits/NervePushout.lean) gives the
universal property with the lower nerve itself.
[GeneratorFaces](WeakUnits/GeneratorFaces.lean) computes both faces on
Θ₄, including the full planar diagrams prescribed for each three-generator.

[VerticalTests](WeakUnits/VerticalTests.lean) uses the Kan lifting
description of a trivial monomorphism, with arbitrary simplicial
parameter inclusions. Injective fibrancy is lifting against all
objectwise monomorphisms passing this test.
[InjectiveDescent](WeakUnits/InjectiveDescent.lean) and
[InjectiveRetracts](WeakUnits/InjectiveRetracts.lean) derive the two
auxiliary lifting conditions from it.
[MappingSpace](WeakUnits/MappingSpace.lean) proves the parameter
adjunction. Core restriction is required to be a trivial fibration of
mapping spaces, as in the local lifting presentation. [GlobeCoproduct](WeakUnits/GlobeCoproduct.lean)
and [PresheafPushout](WeakUnits/PresheafPushout.lean) prove the coproduct
and pushout properties in simplicial presheaves. In
[PastingAfterReflection](WeakUnits/PastingAfterReflection.lean),
`Computad.theorem_1_3` constructs the unique comparison for **any**
such pushout. It is a monomorphism. Mapping into any injectively fibrant
Segal object gives a trivial fibration with a fibrewise contraction.
[LocalizedDetection](WeakUnits/LocalizedDetection.lean) turns this
test into an objectwise homotopy equivalence after each replacement
using its mapping property.

### The obstruction on a punctured diagram (§9)

Let P be a contravariant diagram of contractible Kan complexes on a
small category J with a natural family of Kan fibrations to a common
target Z. A section of its [based limit](WeakUnits/BasedLimit.lean)
is a coherent cone and a single value in Z to which that cone projects.
[ConnectedConstants](WeakUnits/ConnectedConstants.lean) proves that the
ordinary coherent limit of P is contractible. [ConeObstruction](WeakUnits/ConeObstruction.lean)
proves that the based limit has a point exactly when the map from the
nerve of J to Z obtained from any cone is homotopic to a constant.

[ObstructionDegrees](WeakUnits/ObstructionDegrees.lean) gives three tests
for contractibility of the based limit. It suffices that the index nerve
be contractible, or that J be connected and Z be a 0-type. For connected
J and a 1-type Z, one point in the based limit suffices. The proofs give
extensions from every simplicial subset. [PathCones](WeakUnits/PathCones.lean)
interchanges paths from a chosen constant with coherent cones of paths.
[ConstantPathFibres](WeakUnits/ConstantPathFibres.lean) checks the fibres
of the resulting comparison by evaluating a diagram of 0-types.

[LoopObstruction](WeakUnits/LoopObstruction.lean) proves the 1-type
criterion at any base vertex. It uses the pullback of the fibration of
paths starting at the image of that vertex. A lifted edge zigzag starting
with the stationary path and returning over the vertex must end in the
stationary component of the fibre. [MonodromyFibre](WeakUnits/MonodromyFibre.lean)
then gives a trivial fibration on the selected component of the pullback.
[NerveObstruction](WeakUnits/NerveObstruction.lean) proves functoriality
under substitution. [PaddedObstruction](WeakUnits/PaddedObstruction.lean)
applies the criterion to the projected flag map in the padding model.

[PureFactors](WeakUnits/PureFactors.lean) defines proper factors using all
proper subpastings in all presentations and closes this relation under
iteration. For a pure set presheaf and a cell whose proper factors are
already present, [FactorOverlap](WeakUnits/FactorOverlap.lean) computes
the intersection with each new shape. On the principal globe this gives
the lower boundary. [TermPresentations](WeakUnits/TermPresentations.lean)
identifies the remaining new sections and their maps with the category
of nonglobular presentations of that cell and active refinements.

[WeightedContraction](WeakUnits/WeightedContraction.lean) uses the initial
factorization of each new section to contract the simplicial replacement
over it. [CoherentSolutions](WeakUnits/CoherentSolutions.lean) descends
coherent labels to strict labels relative to the prescribed data.
[RelativeAssembly](WeakUnits/RelativeAssembly.lean) also treats arbitrary
simplicial parameters and their prescribed subobjects.
[PrincipalFibration](WeakUnits/PrincipalFibration.lean) proves the Kan
lifting condition on the projections to the principal value. The
proper-part test gives acyclic entries in [StageObstruction](WeakUnits/StageObstruction.lean).

For Segal fibrant targets, [PurePathCriterion](WeakUnits/PurePathCriterion.lean)
characterizes extension with both endpoints fixed by nullhomotopy on the
actual presentation nerve. [PureObstruction](WeakUnits/PureObstruction.lean)
proves independence of the auxiliary cone and the three tests above.
[SubstitutionObstruction](WeakUnits/SubstitutionObstruction.lean) gives the
pullback formula for substitutions of labels carrying old terms to old
terms. [PureNullSubstitution](WeakUnits/PureNullSubstitution.lean) applies
this formula with only proper-factor data at the substituted term.
[SubstitutedPaths](WeakUnits/SubstitutedPaths.lean) specializes this result
to the two-dimensional path problem and the minimal closed family of
proper factors.

[MovingPathSpace](WeakUnits/MovingPathSpace.lean) transports along the
boundary edge, identifying the space of lifts with a path space in the
initial fibre. [TransportedObstruction](WeakUnits/TransportedObstruction.lean)
gives the resulting obstruction map. The construction factors through
the acyclic space of lifts with just the final vertex prescribed.
[IteratedTruncation](WeakUnits/IteratedTruncation.lean) defines higher
truncation recursively using strict Kan path fibres and proves invariance
under homotopy equivalence.

[UnitComparison](WeakUnits/UnitComparison.lean) identifies object paths
with the equivalence components in the hom space. For a complete
Θₙ-space with 0-truncated top homs it gives an n-truncated object space.
[GlobeLayers](WeakUnits/GlobeLayers.lean) computes the level n−d for
the d-cell fibres. [GlobularBound](WeakUnits/GlobularBound.lean) handles
arbitrary boundary labels. [BoundaryTransfer](WeakUnits/BoundaryTransfer.lean)
uses the same diagram of proper inert faces to transfer this bound to
the pure site. [ShortSite](WeakUnits/ShortSite.lean) proves that restricting
along the lower pure sieve preserves injective fibrancy.
[CommonReplacement](WeakUnits/CommonReplacement.lean) obtains all four
bounds from a single replacement of the four-dimensional target.

[PathDegrees](WeakUnits/PathDegrees.lean) proves automatic extension in
degree three and the loop criterion in degree two on a connected
presentation category. [FreePresentations](WeakUnits/FreePresentations.lean)
proves `FreeSource.lemma_9_1` for the actual term presentations in all
three degrees. In degree one the walk isomorphism transports the
contraction to these presentations.
[FreeObstruction](WeakUnits/FreeObstruction.lean) proves
`FreeSource.lemma_9_2` for a single presented complete target.
For each nongenerator and any prescribed path on the proper part,
[IdentifyObstruction](WeakUnits/IdentifyObstruction.lean) constructs
the map from the presentation nerve to the path space in the starting
fibre. [ObstructionChoices](WeakUnits/ObstructionChoices.lean) compares
transport choices. [ObstructionCriterion](WeakUnits/ObstructionCriterion.lean)
gives the vanishing test, the based loop test in degree two, automatic
extension in degree three and a contraction whenever an extension exists.

[Geometry.lemma_9_2](Geometry/Geometry/FreeObstruction.lean) gives the
criterion on geometric realizations. For any prescribed comparison on
the old part, extension is equivalent to topological nullhomotopy of
the obstruction map. The space of extensions, when nonempty, is
contractible. In degree two it suffices to check the induced homomorphism
on the ordinary fundamental group at one chosen vertex. In degrees one
and three the proof gives an extension unconditionally.
[ExtensionSpaces](Geometry/Geometry/ExtensionSpaces.lean) compares all
choices of transports by continuous homotopy equivalences.

[TaggedCover](Geometry/Geometry/TaggedCover.lean) takes the diagonal
action on a profile and a discrete fibre. The quotient is a covering.
[TaggedTransport](Geometry/Geometry/TaggedTransport.lean) uses path
lifting to compute the terminal tag from the lifted profile.

[TaggedCharts](Geometry/Geometry/TaggedCharts.lean) extends the fibre
coordinates to the realization of the total simplicial set by compatible
simplex charts. [FrameOnPaths](Geometry/Geometry/FrameOnPaths.lean)
computes the endpoint action along an arbitrary continuous path.

[FrameHomotopy](Geometry/Geometry/FrameHomotopy.lean) shows that a path
whose projection is homotopic to a prescribed edge relative to its ends
has exactly the transport of that edge.

[ContinuousEdgeLift](Geometry/Geometry/ContinuousEdgeLift.lean) lifts the
edge from one end and corrects the other within its fibre component.
This gives a simplicial lift with the two specified vertices and the
original base edge.

[VertexSeparation](Geometry/Geometry/VertexSeparation.lean) extends
arbitrary vertex colourings to continuous profiles, so equality of
realized vertices implies equality before realization.
[ContinuousLiftingCriterion](Geometry/Geometry/ContinuousLiftingCriterion.lean)
proves that the continuous and simplicial lift tests agree for any Kan
fibration, even if the projection is prescribed only up to homotopy
relative to the endpoints.

[ContinuousObstruction](Geometry/Geometry/ContinuousObstruction.lean)
applies this to the restriction map on an attachment. The loop and
nullhomotopy tests decide existence of an actual continuous path above
the specified parametrization. Contractibility here concerns the
realization of the simplicial space of strict extensions.

[FreeContinuousObstructions](Geometry/Geometry/FreeContinuousObstructions.lean)
specializes this test to every composite of the three free layers in
Lemma 9.2.

[VertexTrack](Geometry/Geometry/VertexTrack.lean)
identifies the track of a vertex in the realized cylinder with
the edge of the simplicial homotopy at that vertex.

[RealizedPathMap](Geometry/Geometry/RealizedPathMap.lean)
uses the contraction of based paths to construct a continuous map
from the realization of the fixed-endpoint path object to the
compact-open space of paths.

[PathComponentReflection](Geometry/Geometry/PathComponentReflection.lean)
applies the covering of labelled frames to the fibration which
evaluates a based path at its free end. A homotopy of the resulting
ordinary paths fixes the component of the chosen lift.

[PathSpaceClasses](Geometry/Geometry/PathSpaceClasses.lean)
proves that two points of the realized path object for a Kan complex
are joined precisely when their images are homotopic relative to the
endpoints. In particular the map on components is injective.

[ExtensionHomeomorphism](Geometry/Geometry/ExtensionHomeomorphism.lean)
identifies the realization of strict extensions with the point
inverse of the restriction map between realized objects of paths
with fixed endpoints.

[TwoPathModels](Geometry/Geometry/TwoPathModels.lean)
identifies the simplicial mapping space relative to the two ends of
the interval with the fibre of the based path fibration.

[RestrictionTracks](Geometry/Geometry/RestrictionTracks.lean)
proves naturality of the map to ordinary paths under any map of
simplicial sets, with equality for every value of the parameter.

[TopologicalExtensions](Geometry/Geometry/TopologicalExtensions.lean)
sends the whole realized extension space continuously into the space
of ordinary lifts with the prescribed endpoints and parametrization.
For a Kan fibration the two solution spaces are inhabited together.

[PointFibreObstruction](Geometry/Geometry/PointFibreObstruction.lean)
proves that the point inverse in the realized path model is
contractible exactly when an ordinary lift exists. This statement
does not require a contraction of the compact-open lift space.

[OrdinaryObstruction](Geometry/Geometry/OrdinaryObstruction.lean)
evaluates the obstruction in ordinary paths in the realized starting
fibre. It is independent of the chosen cone and resolution up to
homotopy. Changing the transport induces a comparison through the
realized path objects. An extension gives an explicit nullhomotopy
class after evaluation.

**The entire homotopy fibre.** For a diagram of spaces of local
solutions, [ConeFunctionPullback](WeakUnits/ConeFunctionPullback.lean) identifies the based limit with the pullback
of the inclusion of constants along evaluation on coherent cones.
[ConeHomotopyFibre](WeakUnits/ConeHomotopyFibre.lean) compares this pullback with the homotopy fibre at the chosen
cone. The common resolution in [PointResolutionSpan](WeakUnits/PointResolutionSpan.lean) has two trivial fibrations
with the same projection to the principal value.

This computes the space of *strict* solutions as well.
[DeformationOverBase](WeakUnits/DeformationOverBase.lean) and [RelativeFillerEquivalence](WeakUnits/RelativeFillerEquivalence.lean) keep both the base and the prescribed part fixed.
[ResolvedFillers](WeakUnits/ResolvedFillers.lean) applies this to the relative simplicial replacement.
[PresentationEntry](WeakUnits/PresentationEntry.lean) identifies the section at the start of a string of presentations.
Evaluating there gives a coherent cone. In the other direction
assembly gives a solution on the replacement. The maps in [ResolvedConeMaps](WeakUnits/ResolvedConeMaps.lean)
are inverse in every degree by [EvaluatePacked](WeakUnits/EvaluatePacked.lean) and [RecoverResolved](WeakUnits/RecoverResolved.lean). Consequently
[PrincipalHomotopyFibre](WeakUnits/PrincipalHomotopyFibre.lean) computes the full extension space over the principal value
without any truncation or connectivity assumption.

[PullbackOfEquivalences](WeakUnits/PullbackOfEquivalences.lean) and [BasedFibreTransport](WeakUnits/BasedFibreTransport.lean) allow changes of both the index nerve and the target
of the obstruction. [PureHomotopyFibre](WeakUnits/PureHomotopyFibre.lean) gives the equivalence before and after
boundary transport. In the latter case the map of spaces is
from the extensions with the prescribed endpoints to the homotopy
fibre of `K → Map(D,K)` at the actual obstruction `D → K`, where
`D` is the nerve of proper presentations and `K` is the path
object in the starting fibre.

[ForkSquare](Geometry/Geometry/ForkSquare.lean) verifies the pullback in Mathlib simplicial sets.
[BasedPointFactorization](Geometry/Geometry/BasedPointFactorization.lean) factors the specified point as a trivial cofibration followed
by a Kan fibration. [OtherPointReplacement](Geometry/Geometry/OtherPointReplacement.lean) and [DerivedObstructionFibre](Geometry/Geometry/DerivedObstructionFibre.lean) compare the strict extensions
with the pullback for every fibrant replacement of that point and
give the topological homotopy equivalence for the based path model.

The intermediate presheaf in Lemma 9.2 has a direct construction.
[RelativeStrings](WeakUnits/RelativeStrings.lean) retains the presentation string exactly when the section lies
outside the old part. The full and proper simplicial replacements in
[PresentationStrings](WeakUnits/PresentationStrings.lean) and [ProperPresentationStrings](WeakUnits/ProperPresentationStrings.lean) map to this presheaf and to the old part by [StringAssembly](WeakUnits/StringAssembly.lean).
The resulting square is a pushout by [PresentationAmalgamation](WeakUnits/PresentationAmalgamation.lean). In [StringCoefficients](WeakUnits/StringCoefficients.lean) and [PresentationConeIso](WeakUnits/PresentationConeIso.lean),
evaluation on each string and reconstruction from its first leg
identify the enriched mapping space of a replacement with the space
of coherent cones. Hence the proper-part restriction is a trivial
fibration into each Segal fibrant target, both before and after
attachment ([SegalStringAttachment](WeakUnits/SegalStringAttachment.lean)).

Over the enlarged part, [PrincipalSubpresheaf](WeakUnits/PrincipalSubpresheaf.lean) selects a subpresheaf whose collapse
gives the resolution by a second pushout ([RelativePrincipalPushout](WeakUnits/RelativePrincipalPushout.lean)). To express this
using the globe, [BoundaryTensor](WeakUnits/BoundaryTensor.lean) and [BoundaryTensorPushout](WeakUnits/BoundaryTensorPushout.lean) form the tensor with the nerve
relative to the boundary. The map of [PrincipalStringMap](WeakUnits/PrincipalStringMap.lean) into the principal
subpresheaf is bijective on the active sections by [PrincipalStringFibre](WeakUnits/PrincipalStringFibre.lean).
[GlobeAndBoundary](WeakUnits/GlobeAndBoundary.lean) and [PrincipalWallExtension](WeakUnits/PrincipalWallExtension.lean) identify the two changes of boundary, allowing
distinct boundary sections to have equal old labels. Cancelling
and composing these squares with [PushoutPasting](WeakUnits/PushoutPasting.lean) gives the strict pushout in
[PrincipalPushoutSquare](WeakUnits/PrincipalPushoutSquare.lean). Its augmentation to the original presheaf is an objectwise
homotopy equivalence and restricts to the prescribed inclusion of
the old part.

**Why the square is a homotopy pushout.** The attaching map from
the boundary to the old part can identify different faces. We replace
that map by a monomorphism followed by a trivial fibration ([MonicSpanFactor](Geometry/Geometry/MonicSpanFactor.lean)).
[MonicSpanTest](Geometry/Geometry/MonicSpanTest.lean) tests the comparison from every monic replacement of a leg
and proves that a single replacement with the lifting property suffices.
[CocartesianModels](Geometry/Geometry/CocartesianModels.lean) gives the resulting pullback of Kan complexes on fibrant tests.
[WallReplacement](Geometry/Geometry/WallReplacement.lean) and [WallComparison](Geometry/Geometry/WallComparison.lean) compare the two pushouts over the same changed
boundary. [PastedDerivedSquare](Geometry/Geometry/PastedDerivedSquare.lean) then factors the map to the intermediate object and
applies objectwise gluing to the second pushout. This proves the
relative homotopy pushout after augmentation ([PrincipalHomotopyPushout](Geometry/Geometry/PrincipalHomotopyPushout.lean)). [ProperStringCofibration](Geometry/Geometry/ProperStringCofibration.lean) and
[PurePrincipalSquare](Geometry/Geometry/PurePrincipalSquare.lean) identify both Segal trivial cofibrations, the boundary and
the category of active refinements in the pure case.

**Reading the obstruction from the intermediate path.** With both
the endpoints and the base path fixed, [IntermediateFillers](WeakUnits/IntermediateFillers.lean) gives an acyclic space
of choices. [RelativeDisplay](WeakUnits/RelativeDisplay.lean), [ReadIntermediate](WeakUnits/ReadIntermediate.lean) and [IntermediateCone](WeakUnits/IntermediateCone.lean) evaluate such a choice on the
universal string to obtain a coherent cone. Evaluation in the other
direction ([IntermediateValues](WeakUnits/IntermediateValues.lean), [IntermediateEvaluation](WeakUnits/IntermediateEvaluation.lean), [IntermediateAssembly](WeakUnits/IntermediateAssembly.lean)) recovers all values by pulling back
along the first leg. [PackIntermediate](WeakUnits/PackIntermediate.lean) and [IntermediateConeIsomorphism](WeakUnits/IntermediateConeIsomorphism.lean) show the operations are inverse.
[PrincipalStringEvaluation](WeakUnits/PrincipalStringEvaluation.lean) and [IntermediateObservation](WeakUnits/IntermediateObservation.lean) compute the restriction to each principal globe and
prove it is the prescribed obstruction. [IntermediatePullback](WeakUnits/IntermediatePullback.lean) and [IntermediateComparison](WeakUnits/IntermediateComparison.lean) identify
the two projections of the strict pullback. [IntermediateFibreSpan](WeakUnits/IntermediateFibreSpan.lean) compares it with
the homotopy fibre by two trivial fibrations. [PureIntermediatePaths](WeakUnits/PureIntermediatePaths.lean) and [IntermediateTransport](WeakUnits/IntermediateTransport.lean)
transport the resulting test to paths in the starting fibre.

For any restriction of the presentation diagram, [RestrictedFibreSpan](WeakUnits/RestrictedFibreSpan.lean) gives
commuting maps on both sides of the span. [FibreSpanLaws](WeakUnits/FibreSpanLaws.lean) proves their identity
and composition laws. [BasedRestrictionEquivalence](WeakUnits/BasedRestrictionEquivalence.lean) and [RestrictedIntermediate](WeakUnits/RestrictedIntermediate.lean) give invariance when the induced
map of nerves is an equivalence. [IntermediateLiftTest](Geometry/Geometry/IntermediateLiftTest.lean), [IntermediateLiftCriterion](Geometry/Geometry/IntermediateLiftCriterion.lean) and [LiftObstruction](Geometry/Geometry/LiftObstruction.lean) express the
realized criterion in terms of the actual intermediate paths.
[FreeLiftObstruction](Geometry/Geometry/FreeLiftObstruction.lean) applies it to every eligible composite in dimensions one to three.

**The ordinary pair and arbitrary local data.** The boundary of a
presentation need not embed in the old stage. First take the colimit
of the representables, then take the inverse image of the old stage
under evaluation. This gives the two ordinary colimits, as proved by
the universal properties in [LocalOrdinaryColimits](WeakUnits/LocalOrdinaryColimits.lean), [PresentationOrdinaryColimit](Geometry/Geometry/PresentationOrdinaryColimit.lean) and [PresentationPartColimit](Geometry/Geometry/PresentationPartColimit.lean). A section outside
the old stage has a canonical name over itself. This accounts for the
whole complement ([LocalPresentationComplement](WeakUnits/LocalPresentationComplement.lean)) and gives the pushout ([LocalPairAttachment](WeakUnits/LocalPairAttachment.lean)).

For a pure term, [UnpuncturedPurePresentations](WeakUnits/UnpuncturedPurePresentations.lean) includes the principal globe. It is initial
by [PurePresentationColimit](Geometry/Geometry/PurePresentationColimit.lean). The hypotheses of [ExactProperParts](Geometry/Geometry/ExactProperParts.lean) identify the cuts on representables
with their proper subfunctors. In [PurePartColimit](Geometry/Geometry/PurePartColimit.lean) the map of colimits is induced
by their usual inclusions. [OrdinaryColimitSquare](Geometry/Geometry/OrdinaryColimitSquare.lean) collects the universal properties,
the ordinary attachment, and the homotopy pushout relative to the
proper part.

There are two ways to prescribe endpoints. When they come from the
ambient stage, [PureLocalExcision](WeakUnits/PureLocalExcision.lean) and [PairLiftCriterion](Geometry/Geometry/PairLiftCriterion.lean) compare the solution spaces and the
obstruction maps. One may instead specify arbitrary endpoints on
the colimit and a compatible path on its proper part. [ColimitNerveMap](WeakUnits/ColimitNerveMap.lean) evaluates
a lift on the strings in the punctured category. [ColimitPathObstruction](WeakUnits/ColimitPathObstruction.lean) compares all
transports and identifies the homotopy fibre. [LocalDerivedFibre](Geometry/Geometry/LocalDerivedFibre.lean) gives the same
description with any weakly equivalent fibrant replacement of the
point over the function complex. [LocalContinuousCriterion](Geometry/Geometry/LocalContinuousCriterion.lean) tests the induced fundamental
group map in dimension two. [FreeLocalExtension](Geometry/Geometry/FreeLocalExtension.lean) applies the local statement to all
three free sources. See `LocalExtension.Test.explicit` in [LocalExtensionTheorem](Geometry/Geometry/LocalExtensionTheorem.lean) for
the continuous criterion and the contractibility of the relative fibre.

**The given endpoint maps.** Start with a tower specified by
universal properties. [ConnectedPresentations](WeakUnits/ConnectedPresentations.lean) transports zigzags and reflects proper
factors. [PresentationRank](WeakUnits/PresentationRank.lean) and [TransportPresentations](WeakUnits/TransportPresentations.lean) give the grading on the original terms.
[FreePresentationData](WeakUnits/FreePresentationData.lean) and [TowerPresentationSpaces](Geometry/Geometry/TowerPresentationSpaces.lean) prove connectivity and the contraction in degree
one on this tower. [GradedObstruction](WeakUnits/GradedObstruction.lean) identifies the least stage and gives
the criterion both there and with any allowed additional old terms.
[UniversalObstruction](WeakUnits/UniversalObstruction.lean) and [TowerLiftObstructions](Geometry/Geometry/TowerLiftObstructions.lean) apply it in all three degrees.

For a prescribed path on the proper part, [ReadRelativeHomotopy](Geometry/Geometry/ReadRelativeHomotopy.lean) reads the two
ordinary natural transformations and the homotopy without changing
their boundary values. [ReadRelativeSpace](Geometry/Geometry/ReadRelativeSpace.lean) identifies the entire simplicial space
of extensions, so [ReadHomotopyLifts](Geometry/Geometry/ReadHomotopyLifts.lean) also treats parameter families. [ReadColimitExtension](Geometry/Geometry/ReadColimitExtension.lean)
compares this problem to continuous lifting. In [PrescribedObstructionSpace](Geometry/Geometry/PrescribedObstructionSpace.lean) the homotopy
fibre comparison commutes with evaluation on the principal cell.
[PrescribedObstruction](Geometry/Geometry/PrescribedObstruction.lean) and [PrescribedObstructionMap](Geometry/Geometry/PrescribedObstructionMap.lean) give one obstruction map. An extension exists
precisely when the map is nullhomotopic, equivalently in dimension
two when its map on the fundamental group is trivial. In dimensions
one and three extension is automatic. Whenever an extension exists,
the space of ordinary solutions admits all relative parameter
extensions and has contractible realization. [FreeTowerHomotopies](Geometry/Geometry/FreeTowerHomotopies.lean) takes the
specified replacement of the complete four-dimensional target.

**A test on components.** Let `f : X → Z` be a simplicial map,
with `X` connected and `Z` Kan. Pull the fibration of paths starting
at `f(x)` back along `f`. The fibre at `x` is the loop space at
`f(x)`. If its components are contractible, `f` admits a nullhomotopy
fixed at `x` exactly when the inclusion of this fibre induces an
injection on components. This is the statement of
[LoopsChallenge](LoopsChallenge.lean). It only requires the truncation
bound on this particular loop space.

[OneFibreLoops](WeakUnits/OneFibreLoops.lean) detects the obstruction at one vertex. [PointedSections](WeakUnits/PointedSections.lean) constructs a
section through the stationary path. [BasedLoopCriterion](WeakUnits/BasedLoopCriterion.lean) fixes every degeneracy of
the vertex. [EndpointPullback](WeakUnits/EndpointPullback.lean) and [FibreInclusionTest](WeakUnits/FibreInclusionTest.lean) identify the test on components.
[BasedRealization](Geometry/Geometry/BasedRealization.lean) and [BasedDetection](Geometry/Geometry/BasedDetection.lean) compare it with continuous nullhomotopy relative to
the vertex and with the induced homomorphism on fundamental groups.
For a nongenerating two-cell, [BasedObstruction](Geometry/Geometry/BasedObstruction.lean) and [FaceExtensionTest](Geometry/Geometry/FaceExtensionTest.lean) give all four tests on
a single obstruction map for the prescribed endpoints and homotopy.

Here is the argument recovering simplicial extension from the loop test.

* [RealizedComponents](Geometry/Geometry/RealizedComponents.lean) identifies
  the path components of a realization with its discrete edge components,
  naturally in the simplicial set.
* [FibreClasses](Geometry/Geometry/FibreClasses.lean) transports components
  of a Kan fibre along edges. Fixing coordinates in one base component
  gives a [permutation cocycle](Geometry/Geometry/TransportCocycle.lean).
  Its triangle law follows by lifting the whole simplex at a specified
  vertex. The base need not be Kan.
* [ProfileCover](Geometry/Geometry/ProfileCover.lean) constructs a covering
  for any discrete group. The [chart](Geometry/Geometry/InitialMass.lean)
  of a simplex records the mass of each label on every initial interval
  of its ordered barycentric subdivision into intervals. A sufficiently
  short interval has a unique majority label. This produces an open
  neighborhood disjoint from all its nonidentity translates.
* The [classifying map](Geometry/Geometry/CocycleCharts.lean) respects all
  simplex operators. [DetectedEdges](Geometry/Geometry/DetectedEdges.lean)
  computes lifted endpoints for arbitrary zigzags. If a loop has trivial
  image in the fundamental group, the two lifts agree at the endpoint.
  [TopologicalLoops](Geometry/Geometry/TopologicalLoops.lean) concludes
  that transport fixes the fibre component. Applied to the path fibration,
  [OneTypeDetection](Geometry/Geometry/OneTypeDetection.lean) shows that
  realization reflects nullhomotopy for maps from a connected simplicial
  set to a Kan one-type.

### Pure presentations of a free extension (Lemma 9.1)

[TypedRootMoves](WeakUnits/TypedRootMoves.lean) uses a graph whose vertices are binary cuts. Only the last
multiplication changes, across a ternary string or a matching square.
[BinaryRoots](WeakUnits/BinaryRoots.lean) shows that two cuts lie in one component exactly when their
totals agree. [RootIncidence](WeakUnits/RootIncidence.lean) and [NontrivialDisplays](WeakUnits/NontrivialDisplays.lean) give the corresponding criterion on
presentations if each admits a binary coarsening and each elementary
move admits a common refinement.

[DiagramFrames](WeakUnits/DiagramFrames.lean) and [PuncturedFrameOfTerms](WeakUnits/PuncturedFrameOfTerms.lean) begin with the actual active arrows.
[InnerBinaryPositions](WeakUnits/InnerBinaryPositions.lean) and [BinaryPositionTotals](WeakUnits/BinaryPositionTotals.lean) place a binary cut inside the next layer.
[LiftedRootStrings](WeakUnits/LiftedRootStrings.lean), [PositionedRootSquares](WeakUnits/PositionedRootSquares.lean) and [PositionedRootMoves](WeakUnits/PositionedRootMoves.lean) construct the common refinements and [CoverByActualCuts](WeakUnits/CoverByActualCuts.lean)
accounts for every object, including a shape with one outer column.
[ResolvePresentationRoots](WeakUnits/ResolvePresentationRoots.lean), [ActualRootDisplays](WeakUnits/ActualRootDisplays.lean) and [ActualRootRoutes](WeakUnits/ActualRootRoutes.lean) return the resulting routes to the original
fibre. This construction only needs common refinements for elementary
moves. It gives no contraction in the general case.

[GlobularCutResolutions](WeakUnits/GlobularCutResolutions.lean) and [ExactRootRelabelling](WeakUnits/ExactRootRelabelling.lean) apply the criterion in dimensions one to four.
[ActualRootCriteria](WeakUnits/ActualRootCriteria.lean) transports it to the first three stages specified by freeness.
[RouteComponents](WeakUnits/RouteComponents.lean) and [RouteRecognition](Geometry/Geometry/RouteRecognition.lean) identify joins by continuous paths with finite
zigzags for any small category. [TopologicalRootCriterion](Geometry/Geometry/TopologicalRootCriterion.lean) recognizes a generator by the
emptiness of the realized punctured nerve. For a nongenerator the
space is path connected, and in degree one it is contractible.

[PresentationSpaces](Geometry/Geometry/PresentationSpaces.lean) proves
path connectedness of the geometric realization in degrees one through
three and contractibility in degree one. [SimplexCover](Geometry/Geometry/SimplexCover.lean)
uses the realization adjunction to prove that the simplex charts cover
the space and determine its topology. [ConnectedNerves](Geometry/Geometry/ConnectedNerves.lean)
joins every point to a vertex of its chart, then follows a route of
presentation changes by continuous paths in the nerve.

[FreeGlobularSource](WeakUnits/FreeGlobularSource.lean) takes arbitrary
lower strict layers and a family of generators indexed by parallel sides.
The top layer uses terms modulo the congruence generated by associativity
and rectangular interchange. [PureNativeNerve](WeakUnits/PureNativeNerve.lean)
restricts the resulting positive nerve to pure shapes.
[FreeLetters](WeakUnits/FreeLetters.lean) and
[FreeAlphabet](WeakUnits/FreeAlphabet.lean) identify the original
generators with the cells of arity one. [MeasuredIntervals](WeakUnits/MeasuredIntervals.lean)
and [PureDiagramArity](WeakUnits/PureDiagramArity.lean) show that
restriction preserves the full arity only for active arrows. This
counts every top occurrence, including repeated uses of the same label.

[RootPredicate](WeakUnits/RootPredicate.lean) descends a predicate on
the final operation through the free congruence.
[PureCuts](WeakUnits/PureCuts.lean) gives the binary coarsenings.
[TernaryStrings](WeakUnits/TernaryStrings.lean) and
[ColumnMoves](WeakUnits/ColumnMoves.lean) compare the two cuts of three
columns and the two directions of a rectangle.
[PureRefinementDescent](WeakUnits/PureRefinementDescent.lean) iterates
the argument through the inner directions.
[ConnectedPureNerve](WeakUnits/ConnectedPureNerve.lean) applies it to
reachability by zigzags of active refinements. Every nongenerator admits
a presentation and all its presentations are connected.
For positive paths in a directed graph, [PureStringTerminal](WeakUnits/PureStringTerminal.lean)
gives the stronger contraction to the finest string.

### Horizontal cuts and vertical strings (§10)

[PlanarPresentations](Geometry/Geometry/PlanarPresentations.lean)
proves Lemmas 10.1 and 10.4 on geometric realizations. Connected ports
give a homeomorphism with the vertical string model. Disconnected
ports give a contraction, as does the bound of one branch for a
nongenerator.

[WireDiagrams](WeakUnits/WireDiagrams.lean) assigns a clique to the wires incident to a generator.
Horizontal composition juxtaposes the drawings and vertical composition
identifies the middle wires. [UniqueWireDiagrams](WeakUnits/UniqueWireDiagrams.lean) proves that the resulting relation
and output list depend only on the cell. [NoRouteAcrossSeam](WeakUnits/NoRouteAcrossSeam.lean) and [InputWireSeams](WeakUnits/InputWireSeams.lean) characterize
routes between any two input wires. A route exists precisely when no
seam separates the inputs. At two adjacent inputs the absence of a
route determines a unique pair of horizontal factors.

[PositiveWidths](WeakUnits/PositiveWidths.lean) and
[EdgeSpelling](WeakUnits/EdgeSpelling.lean) derive unique cutting of the
lower arrows from the path model of the free graph. A horizontal product
of two nonempty words gives a seam. [ExpressionSeams](WeakUnits/ExpressionSeams.lean)
tracks these seams through the equations on terms, including interchange.
[ActualSeams](WeakUnits/ActualSeams.lean) proves uniqueness at each input
position and distributes a seam over a vertical product.

[LabelledIntervals](WeakUnits/LabelledIntervals.lean) records one label for each nonempty horizontal interval
and one for each nonempty vertical interval within a column. This retains
composites even when their endpoints do not determine them.
[TableReconstruction](WeakUnits/TableReconstruction.lean) reconstructs a presentation. [RefinementCoordinates](WeakUnits/RefinementCoordinates.lean) encodes a map by a grouping
of columns together with a grouping of rows in each column it covers.
[UniquePanelMaps](WeakUnits/UniquePanelMaps.lean) proves that there is at most one map between any two presentations.
[TableEquivalence](WeakUnits/TableEquivalence.lean) proves the two inverse laws on the actual category.

[TableDichotomy](WeakUnits/TableDichotomy.lean) identifies the single columns with vertical strings by an
order embedding. It is onto exactly when there is no horizontal cut.
With a seam, or for a composite with at most one branch, a fixed table
has a least common refinement with each table. [TableContraction](WeakUnits/TableContraction.lean) uses this operation
to contract the nerve. [TowerTables](WeakUnits/TowerTables.lean) and [TowerTableSpaces](Geometry/Geometry/TowerTableSpaces.lean) transport the isomorphisms,
homeomorphisms and contractions to the original tower of free extensions.

[PanelCategory](WeakUnits/PanelCategory.lean) uses the labelled pure
presentations of the original nerve. [SeamLift](WeakUnits/SeamLift.lean)
inserts a column boundary, splitting every affected row. It proves the
universal property against refinements that expose this seam.
[SeamContraction](WeakUnits/SeamContraction.lean) obtains a contraction
by comparing with the two-column presentation.
[VerticalCategory](WeakUnits/VerticalCategory.lean) gives inverse functors
to the poset of labelled vertical strings when there is no seam.
[HorizontalComparison](WeakUnits/HorizontalComparison.lean) thus reduces
the remaining extension problem to words admitting no horizontal product.
[PortGraph](WeakUnits/PortGraph.lean) defines the incidence graph on
named wires. Two wires are adjacent if they touch a common box. A colour
constant on every box propagates through a vertical product. A change
between neighbouring input colours determines a horizontal seam by
[BoundaryChanges](WeakUnits/BoundaryChanges.lean) and
[PortConnectivity](WeakUnits/PortConnectivity.lean). Conversely, the
two sides of a seam have disjoint sets of descendants.
[HorizontalLemma](WeakUnits/HorizontalLemma.lean) proves the dichotomy
for free graph paths. Disconnected words have contractible presentation
nerves. For connected words the actual category of nontrivial presentations
is isomorphic to the poset of labelled vertical strings.

### The square in the full presentation nerve (Example 10.2)

[SquareAlphabet](WeakUnits/SquareAlphabet.lean) uses the twelve edges
and nine generators over the free positive path layer. The four
[interchange calculations](WeakUnits/SquareRows.lean) yield one word.
The only possible horizontal cuts on the input and output go through
different objects. [SquareStrand](WeakUnits/SquareStrand.lean) counts
A, J and D and proves that every row acts on their strand. Thus
[every proper division](WeakUnits/SquareHeight.lean) has two or three
rows, and every composable pair of refinements contains an identity.
[SquareDivisions](WeakUnits/SquareDivisions.lean) constructs the eight
arrows from the labelled two-row strings to the three-row strings and
separates their eight endpoints by their lengths and box counts.

[SquareStrings](WeakUnits/SquareStrings.lean) reads all eight vertices as interval-labelled strings in
the free quotient. [SquareEvaluation](WeakUnits/SquareEvaluation.lean) evaluates the alternating loop on any
assignment of integer edge weights. It gives zero on differences of
vertex weights and one on a specific additive assignment.
[SquareBoundaries](WeakUnits/SquareBoundaries.lean) tests boundaries against finite integer sums of triangles
formed by *all* pairs of composable refinements. [SquareCertificate](WeakUnits/SquareCertificate.lean) combines the
interchange equations, the bound on the number of rows, the eight
distinct endpoints and the proof that only the zero multiple bounds.

[FirstHomology](WeakUnits/FirstHomology.lean) takes integral one-cycles
modulo boundaries of arbitrary finite integer sums of two-simplices.
Chains are tested by all integer cochains, including the coefficient of
each simplex. [HomologyPrism](WeakUnits/HomologyPrism.lean) proves
homotopy invariance using both triangles of each edge prism.
[SquarePeriod](WeakUnits/SquarePeriod.lean) exhibits an integer cocycle
on the whole division nerve whose value on the eight-edge loop is one.
[SquareNerve](WeakUnits/SquareNerve.lean) transports the class to the
original proper presentation nerve by Lemma 10.1. The period proves
noncontractibility and gives a retraction onto the integers.

[NamingIsomorphism](WeakUnits/NamingIsomorphism.lean) lifts the active
arrows as well as their endpoints. The original class stays nonzero
after naming. [SquarePadding](WeakUnits/SquarePadding.lean) proves that
the labelled substitution with parameter 11 kills it.
[SquareSummand](WeakUnits/SquareSummand.lean) gives a split injection
of the integers into first homology whose entire image lies in the
kernel of the induced map. No classification of other components or
cycles is needed for this conclusion.

[HomologyClassNaturality](Geometry/Geometry/HomologyClassNaturality.lean)
sends an integral cycle to Mathlib's simplicial homology with any
coefficient object in a preadditive category with small coproducts and
homology. The map respects addition and commutes with simplicial maps.
[CocyclePairing](Geometry/Geometry/CocyclePairing.lean) computes the
composite with a cocycle as multiplication by the integral period.
In [IntegralSquareTheorem](Geometry/Geometry/IntegralSquareTheorem.lean)
this gives a split injection of ℤ into the standard integral first
homology of the original presentation nerve, taking one to the class
of the eight-edge cycle.

[PaddingHomology](Geometry/Geometry/PaddingHomology.lean) uses a single
substitution satisfying the factor estimate in Lemma 10.3 to kill
simplicial homology in all positive degrees. Its realization kills
positive singular homology, including the version on vertical strings.
These vanishing statements use homotopy invariance on each side.

The [comparison with singular homology](Geometry/Geometry/SingularClass.lean)
is induced by the unit of the realization and singular complex adjunction.
For any integral simplicial 1-cocycle,
[CirclePullback](Geometry/Geometry/CirclePullback.lean) constructs a
singular cocycle on the realization restricting to the given cocycle on
every edge. It integrates vertex heights over simplices and uses the
real covering of the circle. The construction is natural in the
simplicial set. A cycle of period one thus still has period one after
realization. [RealizedSquareClass](Geometry/Geometry/RealizedSquareClass.lean)
gives a retraction from ordinary singular first homology to ℤ for the
example and identifies the inclusion with the image of the original
simplicial cycle.

The [circle map](Geometry/Geometry/CircleCocycle.lean) sends a simplex
to the weighted average of the heights of its vertices modulo one.
Restriction changes the origin of the heights by an integer, so this
works for all faces and degeneracies. [LiftedEdges](Geometry/Geometry/LiftedEdges.lean)
computes the displacement of a lift from any point of the covering
fibre. [SquareLoop](Geometry/Geometry/SquareLoop.lean) adds the eight
signed displacements and gets one. Hence all integer powers of the
loop are distinct in Mathlib's fundamental group of the realization.
[SquareLoop.example_10_2](Geometry/Geometry/SquarePadding.lean)
transports this conclusion to both the original and the named
presentations. The same substitution of height 11 gives a continuous
nullhomotopy and annihilates the fundamental group at every basepoint
and the full integral first homology defined above.

### Words with at most one branch (§10)

[BranchCounting](WeakUnits/BranchCounting.lean) counts non-unary boxes.
[FactorWeight](WeakUnits/FactorWeight.lean) proves that **every** nonnegative
additive weight decreases weakly under all iterated proper factors. The
proof gives a positive arity by adding the total box count to a sufficiently
large multiple of the weight.

[UnaryBands](WeakUnits/UnaryBands.lean) shows that a word with no branches
splits at each internal wire. Removing a unary band from a word without a
horizontal seam leaves a word without a seam.
[FocusDescent](WeakUnits/FocusDescent.lean) locates the cut before or after
the first marked box. The construction records both labelled factors and
respects the defining equations. It can fail when the mark lies inside a
horizontal product. [SingleBranch](WeakUnits/SingleBranch.lean) proves
that one of the two cuts is defined and interior on every composite without
a seam and with at most one branch. In the unary case we mark every box.

[RowLift](WeakUnits/RowLift.lean) proves the universal property of inserting
the chosen cut. The same construction applied to the one-row strip gives
the two-row base of a contraction.
[SmallContraction](WeakUnits/SmallContraction.lean) proves contractibility
for the nontrivial presentation category of the original word.
[SmallComparison](WeakUnits/SmallComparison.lean) gives relative comparison
on any factor-closed family of these words containing the generators.
[BranchComparison](WeakUnits/BranchComparison.lean) specializes this to a
common replacement and reduces general comparison to extension on words
without a seam and with at least two branches.

**The original pure target.** The injective replacement in §9
[exists on the unaugmented category](Geometry/Geometry/PureReplacementObject.lean).
[Theorem 11.2](Geometry/Geometry/SingleRelativeComparison.lean) uses
two maps into any such replacement. The comparison condition is
equivalent to the five component tests on these maps. The statement
covers the full source, each factor-closed family and each nested
pair of families. The same replacement supplies the obstruction
tests in Lemma 9.2.

**Paths on the whole nerve.** For a given pure replacement, the
[relative comparison theorem](Geometry/Geometry/PureRelativeTheorem.lean)
keeps both comparison maps and the prescribed boundary path on the
original pure nerve. The [change of source](Geometry/Geometry/VaryingChangeSource.lean)
identifies solution simplicial sets, including the version with a varying
boundary path. The same replacement works for every strict source.

**Free sources given by a universal property.** In [UniversalRelativeTheorem](Geometry/Geometry/UniversalRelativeTheorem.lean) a source
can consist of any successive free extensions. At a step one specifies
a set of generators, a parallel pair in the given lower skeleton for
each generator, and their images in the next stage. The condition in
[FreeAssignments](WeakUnits/FreeAssignments.lean) asks for a unique strict map extending any compatible assignment
to another nonunital target. [UniversalEdges](WeakUnits/UniversalEdges.lean), [UniversalPlanes](WeakUnits/UniversalPlanes.lean) and [UniversalSolids](WeakUnits/UniversalSolids.lean) verify this
property for the term constructions. [FreeIdentification](WeakUnits/FreeIdentification.lean) and [ReindexAssignments](WeakUnits/ReindexAssignments.lean) give the
identifications used by [NonunitalTower](WeakUnits/NonunitalTower.lean), simultaneously respecting all lower
inclusions and generators.

[TransportPureFactors](WeakUnits/TransportPureFactors.lean) and [TransportGeneratingGlobes](WeakUnits/TransportGeneratingGlobes.lean) transport proper factors and the attaching globes.
[TowerGeneratorImages](WeakUnits/TowerGeneratorImages.lean) identifies the given generating cells in both directions.
[IntrinsicClosedFamilies](WeakUnits/IntrinsicClosedFamilies.lean) therefore allows the closed families to be specified in the
given nerve. [FreeTowerEndpoints](WeakUnits/FreeTowerEndpoints.lean) keeps both strict projections fixed. [UniversalHeights](WeakUnits/UniversalHeights.lean) deduces
the empty higher layers from the universal property. The three
comparison proofs in [UniversalEdgeExtension](WeakUnits/UniversalEdgeExtension.lean) and [UniversalHigherExtensions](WeakUnits/UniversalHigherExtensions.lean) yield [UniversalSourceComparison](WeakUnits/UniversalSourceComparison.lean). Finally [IntrinsicPathSpaces](Geometry/Geometry/IntrinsicPathSpaces.lean) and
[IntrinsicPairComparison](Geometry/Geometry/IntrinsicPairComparison.lean) realize the solution spaces on the original pair of maps, also
for nested closed families.

**Changing the two-cell images.** [The substitution](WeakUnits/ChangedStrictMaps.lean)
is a strict map from the same free source, agrees with the prescribed
values on every generator and recovers the original map when the original
values are used. [Lemma 11.1](Geometry/Geometry/PureChangeTheorem.lean)
uses an arbitrary ordinary subpresheaf containing the initial domain,
with both paths in the given pure replacement. It suffices to assume
equivalence of the replacements on the first side. The extension on
the second side already supplies the needed compatibility.

For a tower specified by its outgoing universal properties,
[IntrinsicReplacements](WeakUnits/IntrinsicReplacements.lean) constructs the unique strict extension of the new values.
It agrees on the previous skeleton and evaluates to the chosen cell
at each original generator. [RebasedValues](WeakUnits/RebasedValues.lean) and [RebasedEquivalence](WeakUnits/RebasedEquivalence.lean) identify that map and
the equivalences over each boundary in the free term model.
[UniversalSubdomains](WeakUnits/UniversalSubdomains.lean) identifies the lower and generating domains and accounts
for **every** subpresheaf at height four. [RebasedScenes](WeakUnits/RebasedScenes.lean) tracks both
labellings. [RestorePaths](WeakUnits/RestorePaths.lean) transports the implication about the two paths.
[UniversalChanges](WeakUnits/UniversalChanges.lean) applies the two-dimensional change argument directly,
without using the relative comparison of Theorem 11.2.
[RealizedRestoration](Geometry/Geometry/RealizedRestoration.lean) and [UniversalChangeTheorem](Geometry/Geometry/UniversalChangeTheorem.lean) give the result on the specified ordinary
subfunctor, with exactly the original homotopy on the generators.

### Relative comparison (Theorem 11.2)

[PlainRelativeComparison](Geometry/Geometry/PlainRelativeComparison.lean)
takes the two labellings as natural transformations on the ordinary
pure site. A family with parameter `K` is a transformation from the
source tensored with `Δ[1] ⊗ K`. With both endpoints fixed,
[MovingPathExtension](Geometry/Geometry/MovingPathExtension.lean)
extends these families across every simplicial monomorphism, allowing
the prescribed path on the smaller domain to vary. For one prescribed
path, [PlainPrismRealization](Geometry/Geometry/PlainPrismRealization.lean)
identifies the simplicial set of extensions and gives a homeomorphism
on realizations. This applies to all three free sources, including
nested closed families of terms. [PlainChangeTheorem](Geometry/Geometry/PlainChangeTheorem.lean)
proves Lemma 11.1 for homotopies on any subfunctor containing the
generators and the lower skeleton.

[FullComparison.theorem_11_2](Geometry/Geometry/FullComparisonTheorem.lean)
works on the pure four-dimensional site in all three cases. The source is
the four-dimensional nerve with empty higher cell sets. The endpoints are
the composites of the strict source maps with the two given labels.
[PrescribedFullLabels](WeakUnits/PrescribedFullLabels.lean) verifies these
equalities for the extension from each generating height. A closed family
contributes all its presentations in addition to the lower skeleton and
the generating globes.

The [order isomorphisms](Geometry/Geometry/FullHeightOrders.lean)
identify the complete lattices of Mathlib subfunctors. For any inclusion,
[solutionHomeo](Geometry/Geometry/RealizedPathChange.lean) identifies
the realized extension spaces with both endpoints and the edge fixed.
This also lets [Lemma 11.1](WeakUnits/FullChangeTheorem.lean) quantify
over every subpresheaf of the four-dimensional nerve containing the
generators and the lower skeleton.

[Geometry.theorem_11_2](Geometry/Geometry/TheoremEleven.lean)
gives continuous lifts with the parametrization of the prescribed
edge unchanged. It also contracts the realization of the space of
extensions. For families the underlying map is restriction between
realizations of the two fixed-endpoint path complexes.
[RelativeTracks](Geometry/Geometry/RelativeTracks.lean) verifies
the projection and stationarity equations at every time in each
simplex. [SpacesOfLifts](Geometry/Geometry/SpacesOfLifts.lean)
contracts the compact-open space of lifts of any continuous family
into the base of that map. The parameter may be any topological
space, including the empty space.

[TheoremEleven](WeakUnits/TheoremEleven.lean) gives a simultaneous
statement for two pure labellings and every pair of strict maps from a
free source in dimensions one through three.
[PureFibreTests](WeakUnits/PureFibreTests.lean) states the hypotheses as
surjectivity on components of objects and of the first three cell spaces
at each parallel boundary, with bijectivity at dimension four.
[StrictPathFamilies](WeakUnits/StrictPathFamilies.lean) needs just two
of these hypotheses in degree two and no coverage in degrees one and
three. [NativeWalkFamilies](WeakUnits/NativeWalkFamilies.lean)
transports a closed family across the actual isomorphism of path nerves.

The chosen family may omit generators. [NestedFamilies](WeakUnits/NestedFamilies.lean)
takes the union with the generator subpresheaf and proves the following
stronger statement. A path fixed on the union for a smaller family extends
over the union for any larger one and over the whole source. Its extension
space admits a contraction. Restriction of path spaces with fixed endpoints
is a trivial fibration, so this also works with parameters relative to
a subobject. [CancelPathRestriction](WeakUnits/CancelPathRestriction.lean)
deduces the intermediate restriction by cancellation over the generators.

[PureWordComparison](WeakUnits/PureWordComparison.lean) and
[WordPathTheorem](WeakUnits/WordPathTheorem.lean) treat arbitrary
nonempty paths in a directed graph. [AlphabetFiltration](WeakUnits/AlphabetFiltration.lean)
builds the order and the relative attaching pairs for a free layer.
[AlphabetComparison](WeakUnits/AlphabetComparison.lean) and
[FreeThreeComparison](WeakUnits/FreeThreeComparison.lean) apply the
connectedness theorem in degree three. For a single replacement of a
complete four-dimensional target with truncated top homs, the path
space over a prescribed generator path admits all simplicial boundary
fillers. The same proof works for every family closed under taking
proper factors and containing the generators. In degree two the proof
below supplies existence for each word.

The six theorems in [RelativeComparison](WeakUnits/RelativeComparison.lean)
give the full-nerve and closed-family conclusions in each degree.
They use one injectively fibrant replacement of the pure restriction of
a complete Segal Θ₄-space with 0-truncated top homs. For graph paths
and three-dimensional words the endpoints can be arbitrary labellings.
For two-dimensional words we take strict maps to the two labelled
four-categories with the coverage conditions below. For each prescribed
path on the lower skeleton and the generating globes the fibre of
restriction with fixed endpoints has a section over a point and a
contraction to it.

[PureFiltration](WeakUnits/PureFiltration.lean) uses the total term of
each section to identify its first stage between two downward closed
families. [FactorFiltration](WeakUnits/FactorFiltration.lean) glues
labels over all proper factors, including at limit stages.
[FixedMapFibration](WeakUnits/FixedMapFibration.lean) and
[VariableParameter](WeakUnits/VariableParameter.lean) allow the path
on smaller terms to vary over the parameter while the endpoints stay
fixed. [FamilyPaths](WeakUnits/FamilyPaths.lean) obtains a trivial
fibration on paths from the single-term tests.

[GeneratingGlobes](WeakUnits/GeneratingGlobes.lean) attaches the
generators along their boundaries. [GlobePathProduct](WeakUnits/GlobePathProduct.lean)
identifies the relative path space with the product of the individual
globe problems, even for an infinite generating set. For Lemma 11.1,
[GeneratorClasses](WeakUnits/GeneratorClasses.lean) uses representatives
covering the relative path classes together with simultaneous extensions
of these representatives. [GeneratorSquare](WeakUnits/GeneratorSquare.lean)
chooses the right side of the comparison square and lifts it backwards.
The latter step is independently checked in the transport configuration.

[NamedOccurrences](WeakUnits/NamedOccurrences.lean) reduces descent
after separating occurrences to bijectivity on nontrivial presentations
of the whole word. Different old factors can have the same image.
[PlanarSubstitution](WeakUnits/PlanarSubstitution.lean) implements the
substitution as a natural map on the actual pure nerve.
[ColourInterchange](WeakUnits/ColourInterchange.lean) and
[ColourTransport](WeakUnits/ColourTransport.lean) allow a pair of labellings
to be read in either direction using the same ordered colours on the wires.
[PortNaming](WeakUnits/PortNaming.lean) assigns addresses to successive wires
from the input ports. [DistinctAddresses](WeakUnits/DistinctAddresses.lean)
proves that no box name repeats. [NamedPresentations](WeakUnits/NamedPresentations.lean)
proves that every presentation of the original connected word has a unique
lift, preserving the shape, total cell and projected labels.
[NamedSource](WeakUnits/NamedSource.lean) pulls back the endpoints on an
arbitrary closed family. [DistinctComparison](WeakUnits/DistinctComparison.lean)
reduces the degree-two problem to words with distinct names and at least two
branches, and constructs the naming data of the simultaneous induction.
[ExcisionSolutions](WeakUnits/ExcisionSolutions.lean) proves a strict
isomorphism of the relative solution spaces in this situation.
[SubstitutionSeed](WeakUnits/SubstitutionSeed.lean) uses data on the
proper factors of the padded word and the nullhomotopy of substitution.
[SeedInduction](WeakUnits/SeedInduction.lean) restores the exact path on
the proper factors of the original word.
[SimultaneousWords](WeakUnits/SimultaneousWords.lean) combines these
steps over different alphabets with a common well-founded measure.
[ComparisonDegrees](WeakUnits/ComparisonDegrees.lean) gives the resulting
three criteria for a single four-dimensional target.

[Relative.Tower](WeakUnits/Relative.lean) orders the dependencies by a
well-founded relation. `lift` turns local boundary lifting outside a fixed
family into lifting for restriction of section spaces. `simultaneous`
uses positive-dimensional boundary lifts, edge transport and a seed
obtained by substitution from smaller auxiliary terms. It gives all
boundary fillers for each factor-closed family. `fixed` gives the same
conclusion in the strict fibre of a prescribed section.

[RelativePaths](WeakUnits/RelativePaths.lean) proves the one-dimensional
extension property for walks closed under consecutive subintervals.
Labels on the finest strings agree with maps on the simplicial subobject.
The theorem `Pasting.Graph.Words.relative_paths` keeps the endpoints and
the path on each generating edge fixed, assuming the same target tests
as for pasting. [RelativeTerminal](WeakUnits/RelativeTerminal.lean) treats
mapping spaces on subdivisions with a terminal object.
[RelativeCones](WeakUnits/RelativeCones.lean) proves a tower comparison
for varying groupoid diagrams with compatible assignments and reductions
of their obstructions. The following induction specializes
the substitution argument to the free planar source.

### Comparing the two evaluations of a padded word

[EvaluatedFamilies](WeakUnits/EvaluatedFamilies.lean) evaluates a pair of
assignments in possibly different alphabets over the same graph paths.
[LetterFactors](WeakUnits/LetterFactors.lean) identifies the generating
globes of a composite with the letters occurring in it.
[SurvivingLetters](WeakUnits/SurvivingLetters.lean) proves that the
multiplicity of each old letter survives the substitution.
[PaddedInputs](WeakUnits/PaddedInputs.lean) extends the prescribed paths
to the enlarged source using one test per generating wire. Restriction
recovers the original lower path exactly.

[ChangeAlphabet](WeakUnits/ChangeAlphabet.lean) uses one free alphabet
whose letters record a value, a replacement term and a choice of
representative. [TrackRepresentatives](WeakUnits/TrackRepresentatives.lean)
restricts a relative homotopy on this alphabet to any family of
generators. Its coverage test is on the components of individual
globe fibres. [InterpretedPadding](WeakUnits/InterpretedPadding.lean)
computes both added sheets using the chosen unit on each wire.
[PaddedChanges](WeakUnits/PaddedChanges.lean) applies the homotopy to
these particular replacements.

[PaddedInduction](WeakUnits/PaddedInduction.lean) simultaneously handles
all alphabets, factor-closed families and assignments over fixed graph
paths. It recurses on proper factors of both the named and the padded
word. [FreeTwoInduction](WeakUnits/FreeTwoInduction.lean) formulates the
induction in terms of the changes and the labelled contraction.
The proofs below supply both inputs.

### Weak units in the comparison (§11)

[TransportSection](WeakUnits/TransportSection.lean) transports a section
along a homotopy equivalence of Kan complexes and controls its class
over every original vertex. [TransportIdentities](WeakUnits/TransportIdentities.lean)
applies this to the two equal faces of a globe. An identity class
consists of cells joined to an actual degeneracy by a path on which
both faces move together. [IdentityAtSource](WeakUnits/IdentityAtSource.lean)
also recognizes such paths before replacement.
[WireCoverage](WeakUnits/WireCoverage.lean) chooses a letter in the
identity class at every generating wire from surjectivity on components
at those loop boundaries. [UnitsOnWires](WeakUnits/UnitsOnWires.lean)
joins the two choices over *any* prescribed path on that wire.

[BinaryDegeneration](WeakUnits/BinaryDegeneration.lean) treats a binary
diagram whose lower restriction factors through a collapse.
[HorizontalUnitChart](WeakUnits/HorizontalUnitChart.lean) and
[VerticalChart](WeakUnits/VerticalChart.lean) verify the restrictions
for the actual planar products. [BinaryUnitLaws](WeakUnits/BinaryUnitLaws.lean)
proves horizontal closure and both vertical actions in the fixed
boundary fibre. [UnitSheets](WeakUnits/UnitSheets.lean) iterates these
laws for every sheet in the substitution.
[ActingUnits](WeakUnits/ActingUnits.lean) obtains a representative for
this action from the globe coverage of the homotopy.

[ComparisonWithUnits](WeakUnits/ComparisonWithUnits.lean) can use chosen
unit letters. [ComparisonFromCoverage](WeakUnits/ComparisonFromCoverage.lean)
eliminates that choice. The construction of compatible displacements
below gives the nullhomotopy on **labelled** presentations for all the
remaining words.

### From three-cells to relative paths (Lemma 11.1)

[ChangingTwoCells](WeakUnits/ChangingTwoCells.lean) gives the lemma
with the hypothesis in the iterated hom. Each new cell is an actual
cell of the strict target. [EquivalentSubstitutions](WeakUnits/EquivalentSubstitutions.lean)
proves that this hypothesis is equivalent to the one on relative
paths. [ExtensionByEquivalents](WeakUnits/ExtensionByEquivalents.lean)
deduces an equivalence of the two extension problems with fixed endpoints
on the generator subpresheaf.

[ChangeOnSubpresheaves](WeakUnits/ChangeOnSubpresheaves.lean)
proves the change of generators on every subpresheaf containing the
generator data. [AlphabetGlobes](WeakUnits/AlphabetGlobes.lean) identifies
the individual generator slots. [StrictGeneratorChanges](WeakUnits/StrictGeneratorChanges.lean)
allows the replacement of each letter by a whole word. It suffices to
supply a relative path on one side. The common path on the lower skeleton
and the path between the replacements determine the other side.

[PathClassesByCells](WeakUnits/PathClassesByCells.lean) and
[ParallelFibre](WeakUnits/ParallelFibre.lean) compare a space of cells
with the relative path space. Suppose the pair of faces is a Kan
fibration over parallel pairs and the final face is an equivalence.
After fixing that face, both the cell space and the space of paths
ending there are acyclic. The starting face on each is a fibration.
Any homotopy of the faces over the base therefore induces a homotopy
equivalence on the strict fibres with both endpoints fixed.

[EquivalentGlobeCells](WeakUnits/EquivalentGlobeCells.lean) transfers
completeness to the union of components meeting degeneracies in the
replacement. [ThirdGlobePaths](WeakUnits/ThirdGlobePaths.lean) applies
the fibre theorem to these components. [CutCompleteness](WeakUnits/CutCompleteness.lean)
derives the required three-globe test from the given four-dimensional
target. [SieveHomotopy](WeakUnits/SieveHomotopy.lean) constructs the
relative homotopy when two maps agree in lower degrees and agree
after precomposition by an objectwise equivalence. This follows by
reflection of components of the strict fibres of restriction to the
lower sieve and also works for a nonmonic comparison.

[ChangeDiagram](WeakUnits/ChangeDiagram.lean) reads the homotopy on
a single three-globe. [TracksFromCells](WeakUnits/TracksFromCells.lean)
derives simultaneous paths and their coverage from natural labels
with the correct faces and coverage by three-cells over fixed pairs.
[ComparisonByCells](WeakUnits/ComparisonByCells.lean) uses a single
homotopy for both evaluations.

[ThickenedShapes](WeakUnits/ThickenedShapes.lean) inserts an interval at
every top position. [StringSaturation](WeakUnits/StringSaturation.lean)
propagates equivalence onto the union of identity components along
strings. [ThickeningCompleteness](WeakUnits/ThickeningCompleteness.lean)
iterates this argument over wreath shapes starting from completeness
on the globe. [CanonicalChangeDiagram](WeakUnits/CanonicalChangeDiagram.lean)
constructs the diagram and the deformation relative to lower dimensions.

[ThickenedPorts](WeakUnits/ThickenedPorts.lean) identifies the inserted
positions with the original top ports. [EquivalenceOnWords](WeakUnits/EquivalenceOnWords.lean)
uses binary charts and induction on free words to test membership in
the equivalence components on letters alone. [LabelsOnWords](WeakUnits/LabelsOnWords.lean)
restricts ordinary replacement labels to these components while
retaining coverage at each fixed boundary. [ComparisonByReplacements](WeakUnits/ComparisonByReplacements.lean)
therefore needs no choice of deformation or diagram of changes.

### Comparison from strict maps (§11)

[MovingSystems](WeakUnits/MovingSystems.lean) extends a product-preserving
map with a change of shapes through a wreath step. [MovingFaces](WeakUnits/MovingFaces.lean)
shows compatibility with a family of faces. [ThreeLayerNerve](WeakUnits/ThreeLayerNerve.lean)
includes the first three layers into the strict four-dimensional nerve.
[ThreeLayerReadout](WeakUnits/ThreeLayerReadout.lean) computes this inclusion on globes.

For each strict map on objects and wires, [StrictAlphabet](WeakUnits/StrictAlphabet.lean)
takes all two-cells at the prescribed boundaries as letters.
[StrictRaisedWords](WeakUnits/StrictRaisedWords.lean) applies both products to
three-cells, and [StrictReplacements](WeakUnits/StrictReplacements.lean)
proves both face identities on arbitrary diagrams by the free universal property.
[RecognitionFibres](WeakUnits/RecognitionFibres.lean) takes the two required
surjectivity tests on components of the rectangular fibres at
`(1,1,0,0)` and `(1,1,1,0)`. [StrictCoverage](WeakUnits/StrictCoverage.lean)
deduces coverage of the required loops and changes at the whole fixed boundary.

[StrictInput](WeakUnits/StrictInput.lean) identifies the map induced directly
by a strict map on the free source with evaluation by its generator values.
[ComparisonForStrictMaps](WeakUnits/ComparisonForStrictMaps.lean) proves
`StrictInput.relative` for every factor-closed domain and
`StrictInput.comparison₂` for the full nerve. The proof uses
`Comparison.Grading.arms` and gives all simplicial boundary
fillers in the fibre at each prescribed path.

### The simultaneous induction (§§10–11)

[PureSubwords](WeakUnits/PureSubwords.lean) treats arbitrary iterated
proper factors of a free two-dimensional word, allowing independent
row intervals in its columns. [DirectedPaths](WeakUnits/DirectedPaths.lean)
shows that directed routes with specified endpoint ports and ordered
box labels are invariant under associativity and interchange.
[BranchBridge](WeakUnits/BranchBridge.lean) proves that a connected word
with at least two branches has a route through two branches.

[ExteriorArms](WeakUnits/ExteriorArms.lean) minimizes the number of
boxes on **all input and output arms** over comparable pairs of minimal
and maximal branches. [NaturalNames](WeakUnits/NaturalNames.lean)
defines this count for repeated letters by naming occurrences and proves
that changing the labels preserves it. [ExteriorRank](WeakUnits/ExteriorRank.lean)
proves strict descent on every iterated proper factor for the triple
of branch count, minimum exterior count and area. The middle coordinate
is zero for words with no branches.

[MinimizingBranches](WeakUnits/MinimizingBranches.lean) rules out equality
of the two selected branches in a connected diagram with at least two
branches. [OptimalPivot](WeakUnits/OptimalPivot.lean) constructs a
substitution from a minimizing pair. [SimplePadding](WeakUnits/SimplePadding.lean)
checks that the inserted occurrences are fresh. [PaddedRoutes](WeakUnits/PaddedRoutes.lean)
transports paths through both ends of a padded occurrence.
[PreservedArms](WeakUnits/PreservedArms.lean) shows that the protected
arms keep their counts and that the other pairs cannot lower the minimum.
[AllArmsPadding](WeakUnits/AllArmsPadding.lean) combines this equality
with the labelled nullhomotopy and strict descent for the same substitution.
[ArmsGrading](WeakUnits/ArmsGrading.lean) supplies this measure to
the relative comparison. [SquareOptimal](WeakUnits/SquareOptimal.lean)
proves that its height-11 substitution for Example 10.2 kills the full
first homology and has the required descent.

[PaddingGrade](WeakUnits/PaddingGrade.lean) also accepts an independent
measure, `Grading.routes`. For positive branch count its second
coordinate minimizes the sum of the two exterior unary runs on a
single route among the routes of maximum branch depth.
[RouteTrimming](WeakUnits/RouteTrimming.lean) shortens optimal routes
when all branches survive a restriction. For a proper factor of a
seamless word of positive branch count at least one step is lost.
[RouteGrade](WeakUnits/RouteGrade.lean) proves well-foundedness and strict
descent on proper factors, including those of a word padded without
increasing the second coordinate.

[RouteSignatures](WeakUnits/RouteSignatures.lean) transports route codes
through substitutions. [ImageSeams](WeakUnits/ImageSeams.lean) recovers
every horizontal cut of a substitution by seamless words.
[PadRank](WeakUnits/PadRank.lean) proves that separating occurrences
preserves the measure and gives descent for all factors after a
substitution satisfying the branch and protected-route conditions.

### Interval strings and repeated labels

The [independent statement](PaddingChallenge.lean) of Lemma 10.3
uses paths with matching port numbers. A string records the product
of every nonempty interval. The order selects cuts and compares
the corresponding products. [Erasure](WeakUnits/NamedStrings.lean)
induces an order isomorphism after the occurrences have been given
distinct names, even when the original generators repeat.

For a connected word with at least two branches,
[one schedule](WeakUnits/WirePaddingStatement.lean) attains the
minimum over all exterior arms. Every proper subword of its image
has fewer branches or has as many branches and a strictly smaller
minimum. A word with `t` boxes gives a contraction in `t + 1`
common refinements, each comparing two order maps with a third
order map above both.

[Reading every interval](WeakUnits/StringSubstitutionSquare.lean)
commutes strictly with substitution between connected words.
The [geometric theorem](Geometry/Geometry/RealizedPaddingTheorem.lean)
uses this square for the map on the entire punctured presentation
nerve. It also contracts the map starting on the original strings
by the inverse of occurrence erasure.

### The labelled substitution of Lemma 10.3

[TopologicalPadding](Geometry/Geometry/TopologicalPadding.lean)
proves that the induced continuous maps on labelled presentations
and on vertical strings are nullhomotopic. The same choice of extreme
branches gives the height, the rank bound on every proper factor
and trivial action on the fundamental group at all basepoints.

[UnaryRows](WeakUnits/UnaryRows.lean) constructs one unary operation on
each edge of any nonempty lower path. [SheetCuts](WeakUnits/SheetCuts.lean)
proves the horizontal and vertical cut formulas for rectangles of arbitrary
positive height. [OptionalSheets](WeakUnits/OptionalSheets.lean) leaves the
term unchanged at height zero. [AdjoinUnary](WeakUnits/AdjoinUnary.lean)
enlarges the alphabet with generators indexed by old occurrence, side,
layer, port and edge. Its substitution is defined on the pure nerve.

[SpliceRoutes](WeakUnits/SpliceRoutes.lean) splices routes at a named
box. [ProtectedBranches](WeakUnits/ProtectedBranches.lean) proves
minimality and maximality among all branches of the word for the
two selected branches. Every other box on their protected arms is unary.
[WholeSides](WeakUnits/WholeSides.lean) proves that exposure at the boundary
is uniform on each side. [ShieldAgreement](WeakUnits/ShieldAgreement.lean)
checks that the two ends of every internal wire agree on protection.
Unprotected internal wires receive M letters at each end. An unprotected
exterior wire receives 2M at its only port.

[RealPadding](WeakUnits/RealPadding.lean) and
[ConcreteDescent](WeakUnits/ConcreteDescent.lean) prove that for every
M this substitution gives a connected composite and every proper factor
of its image has smaller rank than the original word.

### From local products to the labelled homotopy (§10)

[LabelledCuts](WeakUnits/LabelledCuts.lean) decorates every strict
interval in a finite ordered set of cuts by its actual product.
[CutsOfDivision](WeakUnits/CutsOfDivision.lean) takes the prefix areas
of a vertical presentation as indices. [CoarseningCuts](WeakUnits/CoarseningCuts.lean)
and [RecoverDivision](WeakUnits/RecoverDivision.lean) realize labelled
flags as divisions, verify all coarsening maps and recover the input
division exactly.

[TileSlide](WeakUnits/TileSlide.lean) gives local equations on nonempty
subwords. A suffix determines the initial part removed from its image
and the remaining tile. For a pair of nested suffixes the equations
specify the label between the displaced cuts. These labels compose
along triples, including the last interval of the division.
[AssembleSlide](WeakUnits/AssembleSlide.lean) handles repeated cuts.
[SlidingIntervals](WeakUnits/SlidingIntervals.lean) keeps original and
displaced cuts together at a moving threshold and proves positivity and
multiplicativity of every strict interval in the resulting flag.

[WindowRefinements](WeakUnits/WindowRefinements.lean) proves naturality
in both the input and the threshold. [SlidingCone](WeakUnits/SlidingCone.lean)
gives a common two-factor coarsening at the final threshold.
[SlidingComparison](WeakUnits/SlidingComparison.lean) identifies the
initial functor on objects and arrows of the actual presentation category.
[SlidingHomotopy](WeakUnits/SlidingHomotopy.lean) obtains the homotopy
as a finite zigzag of natural transformations on nerves.
[SlidingPadding](WeakUnits/SlidingPadding.lean) applies this criterion
to the substitution of Lemma 10.3.

### Moving cuts past the first branch (§10)

We use a different proof of the labelled homotopy. Only cuts whose
suffix contains the first distinguished branch α move. The second
branch still determines which output arms are protected. Write N for
the number of boxes in the original word and take M = N + 2.
For a subword y containing α, let r(y) be the number of strict
predecessors of α present in y. Use the first N + 1 − r(y) layers of
the output sheet of α in the extracted row. This leaves at least one
layer. [PrecedenceSubwords](WeakUnits/PrecedenceSubwords.lean) proves
that precedence restricts to the induced order on subwords with unique
names. [PredecessorHeight](WeakUnits/PredecessorHeight.lean) and
[FeedingPaths](WeakUnits/FeedingPaths.lean) prove that the height
increases strictly when a nonempty prefix is removed and α is still
present. It is unchanged by adjoining a horizontal neighbour or a
vertical factor after α.

[BranchWindow](WeakUnits/BranchWindow.lean) tracks the interval of
inputs feeding α. In the factor immediately above it, every path to
these inputs consists of unary operations. [CutOutside](WeakUnits/CutOutside.lean)
cuts out the middle band at those positions and
[TripleAlignment](WeakUnits/TripleAlignment.lean) proves uniqueness.
[PlainFlanks](WeakUnits/PlainFlanks.lean) and
[StripInlets](WeakUnits/StripInlets.lean) allow the entire initial
inlet sheet to be removed from each leading operation in the flanks.

[DisplacementBridge](WeakUnits/DisplacementBridge.lean) places the
remaining flanking factors after the advanced cut. The positive sheet
between the two heights supplies its middle band. The two ways around
the resulting square have the same labelled product. Consecutive
squares compose. [DisplacementInterchange](WeakUnits/DisplacementInterchange.lean)
treats the two lower positions of α in a rectangle. The other positions
use [DisplayEquations](WeakUnits/DisplayEquations.lean).
[FoldDescent](WeakUnits/FoldDescent.lean) and
[ExtractedFrame](WeakUnits/ExtractedFrame.lean) prove that the whole
construction descends through associativity and rectangular interchange.
[DisplacementLaws](WeakUnits/DisplacementLaws.lean) supplies all the
equations of `TileSlide`, including intervals crossing from a moving cut
to a stationary one. [LabelledPadding](WeakUnits/LabelledPadding.lean)
proves `Construction.padding_lemma` using this homotopy and the descent
inequality for the very same labelled substitution.

**Natural projections.** [StrictActionFunctors](Geometry/Geometry/StrictActionFunctors.lean)
identifies diagrams of raw four-categories and their projections with
Mathlib functors and natural transformations. In each of the three
degrees the [generator criterion](WeakUnits/PreservesStrictGenerators.lean)
is an equality on the images of individual cells with their boundaries.
[The path theorem](Geometry/Geometry/NaturalStrictFamilies.lean) keeps
the two given composites as endpoints. [NaturalStrictSpan](Geometry/Geometry/NaturalStrictSpan.lean)
proves this result and Proposition 12.3 for the same pair of diagrams.

**Spans of enrichments.** [The nerve comparison](Geometry/Geometry/EnrichedDiagramNerve.lean)
identifies the pure restriction of the marked nerve from Proposition 7.4
with the pure nerve of the underlying four-category. Thus
[the path and span theorems](Geometry/Geometry/EnrichedDiagramSpan.lean)
apply to the given diagrams of strict enrichments. Both legs of the span
are strict natural transformations with DK components. Their marked
realizations are objectwise weak equivalences. For every index arrow,
either leg identifies the DK test on the middle diagram with the test
on that end. [Detection](Geometry/Geometry/EnrichedDiagramTests.lean)
uses exactness of the DK class under localization in every positive
dimension.

**Comparison from the realization.** The [unit](Geometry/Geometry/AlgebraicNerveUnit.lean)
followed by a transformation from the realized diagram and the common
target inclusion gives a natural pure-site labelling. Its [five tests](Geometry/Geometry/ComparisonOnNaturalMaps.lean)
at each object are equivalent to weak equivalence of that component.
For a cospan of objectwise weak equivalences, [the two comparisons](Geometry/Geometry/StandardComparisonSpan.lean)
give the prescribed paths and a strict weak span. No separate choice
of labels or proof of the tests is needed here.

[StrictCylinderComparison](Geometry/Geometry/StrictCylinderComparison.lean)
compares the completion of the actual pushout of cylinders on all marked
units with the algebraic realization. Its natural isomorphism takes the
specified label to the algebraic unit. The [criterion on diagrams](Geometry/Geometry/CylinderDiagramCriterion.lean)
therefore tests the given comparison out of the cylinder completion.

For strict enrichments the [tower square](Geometry/Geometry/TowerUnitSquare.lean)
identifies the two restrictions before testing. The map from the
original enriched nerve is the restriction of the cylinder label followed
by the given map of complete models and then by the joint replacement.
[EnrichedCylinderLabels](Geometry/Geometry/EnrichedCylinderLabels.lean)
proves the criterion for this map, and
[EnrichedCylinderSpan](Geometry/Geometry/EnrichedCylinderSpan.lean) gives
paths and one strict DK span for the original diagrams.

**Strict common refinements.** In the [marked-index theorem](WeakUnits/EnrichedRefinement.lean),
the index may itself be a small relative category. The inverse to
reconstruction has DK components. This permits [descent of one span](WeakUnits/WeakRetractionSpans.lean)
along a natural weak retraction. For an ordinary index, the [span criterion](Geometry/Geometry/EnrichedPathsCriterion.lean)
is equivalent to a zigzag after applying any of the indicated realizations.
[Representatives](Geometry/Geometry/EnrichedRepresentatives.lean) of whole diagrams
reflect every weak transition and are unique up to a single strict DK span.
No shortening of a zigzag inside the target is assumed.

**The section on complete models.** For the same pair of functors,
[EnrichedSectionArrows](Geometry/Geometry/EnrichedSectionArrows.lean) gives
the final comparison with the realization of a reconstructed strict
enrichment. [Seven natural arrows](Geometry/Geometry/EnrichedSectionZigzag.lean)
join the identity to realization after the section. They pass through the
specified replacement, marking, bridge, selected realization, presentation
on towers and actual completed pushout. All intermediate objects are complete
with truncated top fibres. [Theorem 1.2](Geometry/Geometry/EnrichedSectionLocalization.lean)
uses this zigzag and a single strict span for the round trip of every
small relative diagram.

### The pure site and diagram comparisons (§12)

[Geometry.lemma_12_1](Geometry/Geometry/NaturalExtensions.lean)
proves the same continuous lifting result for whole diagrams of
natural paths and for nested stable families.
[Geometry.lemma_12_2](Geometry/Geometry/BinaryFamilies.lean)
proves the deformation over the union of the core and the lower
skeleton for binary products in arbitrary positive dimension.

For diagrams of arbitrary free extensions, [UniversalNaturalTheorem](Geometry/Geometry/UniversalNaturalTheorem.lean) gives Lemma 12.1
with natural homotopies in the ordinary functor category. [SubfamilyTests](WeakUnits/SubfamilyTests.lean) and
[SubdiagramTests](WeakUnits/SubdiagramTests.lean) reduce extension on nested stable subdiagrams to the restrictions
tested on each arrow of the index. [PreserveFreeBoundaries](WeakUnits/PreserveFreeBoundaries.lean) requires the transition maps
to preserve the given generators. [FreeDiagramShapes](WeakUnits/FreeDiagramShapes.lean) extends each of the three
diagrams to the four-dimensional site. [NaturalFreeTowers](WeakUnits/NaturalFreeTowers.lean) uses the strict
projections at the target of each transition to check the arrow tests.
[IntrinsicNaturalTheorem](WeakUnits/IntrinsicNaturalTheorem.lean) then supplies the natural lifting property. [IntrinsicDiagramPrisms](Geometry/Geometry/IntrinsicDiagramPrisms.lean) and [IntrinsicDiagramFamilies](Geometry/Geometry/IntrinsicDiagramFamilies.lean)
identify the endpoints and the actual spaces of extensions.

[Families.lemma_12_1](Geometry/Geometry/FullNaturalTheorem.lean)
uses natural transformations on the original pure site in dimension
four. The two endpoints are the [composites](Geometry/Geometry/DiagramStrictEndpoints.lean)
of the strict projections with the supplied labels. For a fixed
homotopy on the generators and lower cells, an
[extension simplex](Geometry/Geometry/DiagramPrismComplex.lean) in
degree `n` is a natural transformation from the source times
`Δ[1] × Δ[n]` with the two time faces and the restricted homotopy
prescribed. The [simplicial isomorphism](Geometry/Geometry/DiagramPrismIso.lean)
commutes with every operator on the parameter. This complex admits
extension across any monomorphism of simplicial sets and its realization
is contractible. The conclusion holds for nested stable families as well.
The same comparison data give the strict span of Proposition 12.3.

[NaturalPathTheorem](WeakUnits/NaturalPathTheorem.lean) gives Lemma 12.1
and its extension to any two nested families stable under the diagram maps.
[FactorsDiagram](WeakUnits/FactorsDiagram.lean) derives stability of all
presentations from stability of the total terms.
[ProjectPaths](WeakUnits/ProjectPaths.lean) proves that the restrictions
on strict natural mapping spaces are Kan fibrations by solving local
lifting problems at the arrows. [NaturalFactors](WeakUnits/NaturalFactors.lean)
then proves the fixed-endpoint trivial fibration and contracts the fibres
over the given natural paths. [CellwiseSpan](WeakUnits/CellwiseSpan.lean)
uses the same component tests for Proposition 12.3. Each target may be
presented separately, with no choice of compatible presentations at the
arrows. [RelativeCellSpan](WeakUnits/RelativeCellSpan.lean) also allows
marked arrows in the indexing category.

**Passing from individual arrows to a natural family.** The independent
[NaturalChallenge](NaturalChallenge.lean) fixes two diagrams, a map
of sources, a prescribed subfamily and its compatible base. For each
arrow from `a` to `b` the test uses the source at `b` and the target at
`a`. It asks that the space of solutions extend over every simplicial
inclusion. The conclusion includes an actual natural lift and the same
extension property for its space of choices. The target test in
[RetractableTargets](WeakUnits/RetractableTargets.lean) follows from diagram injectivity. It suffices to retract the
inclusion into the incoming-arrow resolution. In [NaturalExtension](WeakUnits/NaturalExtension.lean) the strict
fibre in the challenge agrees by definition with the filler space in
the library. The application to generator subdiagrams supplies the
arrow tests separately.

[NaturalPaths](WeakUnits/NaturalPaths.lean) proves the naturality step
in Lemma 12.1 for any small indexing category. Given an injectively
fibrant diagram of targets and compatible ends and boundary path, it
suffices to solve the extension problem from the source to the target
specified by each arrow, with contractible choices. [SpecifiedEnd](WeakUnits/SpecifiedEnd.lean)
uses only these particular lifting problems. [IncomingResolution](WeakUnits/IncomingResolution.lean)
and [IndexedRectification](WeakUnits/IndexedRectification.lean) give a
strict natural solution. [NaturalFillers](WeakUnits/NaturalFillers.lean)
extends the argument to arbitrary simplicial parameters. The hypotheses
on individual arrows are verified in
[NaturalComparison](WeakUnits/NaturalComparison.lean). Its three theorems
`Span.paths`, `Span.planes` and `Span.volumes` each give an actual natural
path and a contraction of the space of such extensions. The index acts
contravariantly. The hypotheses are a common diagram with a presentation
at each object, a diagram of free sources with generator-preserving
strict arrows, two natural strict projections, natural labels and a
specified path with the given endpoints on the generators and lower
skeleton. In degree two the labels must cover the two middle rectangular
fibres as in Theorem 11.2.

[IndexedLower](WeakUnits/IndexedLower.lean) restricts a splitting of
the slice resolution to each lower height. Injective fibrancy gives
this splitting in height four. [IndexedProjections](WeakUnits/IndexedProjections.lean)
checks stability of the generator subpresheaf from the action on the
actual generators alone. [WalkNerveIso](WeakUnits/WalkNerveIso.lean)
identifies the first free layer in the strict diagram with the positive
graph nerve, including the generator subpresheaf. In degree two,
`Span.across_value` identifies the endpoint for each arrow with the
label of the composite of the transition map and the appropriate
strict projection. There is no separate lifting hypothesis on arrows.

[PureSupportSystem](WeakUnits/PureSupportSystem.lean) constructs the
category of pure shapes with positive maps, with a formal terminal
object to fit the site interface. A restricted presheaf takes the empty
value at the added object. The core there is the full representable.
[TransferCore](WeakUnits/TransferCore.lean) compares the two core tests
on the common category of inert globes. Both diagrams on globes are
fibrant. An objectwise equivalence from the positive restriction of an
injectively fibrant Segal space to an injectively fibrant target thus
makes the target Segal. [PureReplacement](WeakUnits/PureReplacement.lean)
applies this to a constructed replacement of the restriction.

[BinaryTrees](WeakUnits/BinaryTrees.lean) describes the positive arrows recursively on ordered trees.
[GlobularRegions](WeakUnits/GlobularRegions.lean) takes the core to consist of maps factoring through inert
globes. It identifies the additional sections with maps from lower
trees. [PureBinarySections](WeakUnits/PureBinarySections.lean) shows that on a binary target this union consists
exactly of the nonactive maps. [DirectBinaryInclusion](WeakUnits/DirectBinaryInclusion.lean) tests restriction against
arbitrary simplicial inclusions, both in dimension four and for
all finite dimensions. The independent [statement](BinaryChallenge.lean)
includes the wreath category, the site, the lifting conditions and
the region itself.

[BinaryCore](WeakUnits/BinaryCore.lean) identifies the proper part of
the two-globe shape with the union of its core and lower skeleton.
Restriction to this union is a trivial fibration into every Segal
fibrant target. The proof works in all finite dimensions and all
directions of composition. [PureBinaryPorts](WeakUnits/PureBinaryPorts.lean)
enumerates exactly two inert top inputs and proves that two matching
paths over the prescribed lower data give a path on the composite.
[PurePathExtension](WeakUnits/PurePathExtension.lean) proves the
corresponding assertion for any pure shape and all its inputs.

[AdjustEdge](WeakUnits/AdjustEdge.lean) changes both endpoints of
a lifted edge within their fibre components while fixing the entire
base edge. [TransportPairs](WeakUnits/TransportPairs.lean) gives both
surjections when the labels cover the components. If they also separate
components, the relation is the graph of a bijection. These three
statements are independently compared in the transport configuration.

[MatchedPresheaf](WeakUnits/MatchedPresheaf.lean) keeps a lower
boundary and a pair of cells. A path over the boundary is required
to exist. Only the lower path is prescribed. [MatchingSegal](WeakUnits/MatchingSegal.lean)
proves the strict Segal property of this presheaf in every arity.
[MatchingLower](WeakUnits/MatchingLower.lean) identifies its lower
restriction and proves both projections bijective on each top fibre
when the two labels classify the respective fibre components.
[MatchingNaturality](WeakUnits/MatchingNaturality.lean) proves strict
functoriality and naturality of the projections.

[ObjectPairs](WeakUnits/ObjectPairs.lean) starts the strict span with
all pairs of objects linked by an edge in the common target. At each of
the next three levels [PairedGenerators](WeakUnits/PairedGenerators.lean)
retains all pairs of cells and lifts of the prescribed boundary path.
[FreelyPaired](WeakUnits/FreelyPaired.lean) makes this a free layer with
natural projections. [NaturalSeeds](WeakUnits/NaturalSeeds.lean) glues
the generator paths to the old path on the full lower skeleton. Applying
Lemma 12.1 successively gives [PairedTower](WeakUnits/PairedTower.lean),
including the restriction equations at every stage.
[PrescribedRim](WeakUnits/PrescribedRim.lean) evaluates the path on a
formal disk for every parallel boundary, even one without a filler.
[LevelCoverage](WeakUnits/LevelCoverage.lean) and
[MiddleCoverage](WeakUnits/MiddleCoverage.lean) transfer coverage of
components to surjectivity for both projections. Thus
`PairedTower.through_three` needs the common target, object and arrow
coverage, and the two middle rectangular tests.

[NativeBinaryDisks](WeakUnits/NativeBinaryDisks.lean) represents each
of the four products by a section on its binary shape, with both
inputs and the composite specified. [TopPairPath](WeakUnits/TopPairPath.lean)
identifies the two face equations for the graph of top cells with
matching on the entire prescribed lower boundary. Applying Lemma 12.2
gives [TopPairProducts](WeakUnits/TopPairProducts.lean). A cell retains
the projected pair and its boundary, with existence of a path as a
property. [PairedStrictSpan](WeakUnits/PairedStrictSpan.lean) then adds
the top layer naturally and proves that the projections are bijective
on every top fibre when both top labellings classify components.

[CoverIdentityActions](WeakUnits/CoverIdentityActions.lean) shows that
any such strict comparison preserves and reflects identity actions.
[MarkedTriangleMap](WeakUnits/MarkedTriangleMap.lean) compares both
inputs and the output of the realized binary span. Using
[TranslationReflection](WeakUnits/TranslationReflection.lean), one
can reflect weak translations from the target as soon as the map on
realized homs is an equivalence. [CoverRecursive](WeakUnits/CoverRecursive.lean)
starts with the bijection on top cells and proves the successive
hom equivalences and weak unit tests. This gives the recursive source
condition on the middle object, unit preservation by the transition
maps, and the Dwyer–Kan condition on each projection.
[RecursiveStrictSpan](WeakUnits/RecursiveStrictSpan.lean) and
[DiagramStrictSpan](WeakUnits/DiagramStrictSpan.lean) assemble the
span in the relative category `withHoms` for any small indexing
category. In §13 the following constructions supply the common target
and all the component tests.

### Localization (Theorem 1.2, §13 and Corollary 15.2)

[RelativeGenerator](WeakUnits/RelativeGenerator.lean) constructs Q
on all complete Segal Θ₄-spaces with 0-truncated top fibres, preserving
and reflecting equivalences. [SectionLemma](WeakUnits/SectionLemma.lean)
gives a natural zigzag X → RX → ΛRX ← Real(ZX) → Real(QX), using the
selected positive nerve and marks of QX. [NerveSection](WeakUnits/NerveSection.lean)
gives four homotopies natural in both simplicial indices.
[RecoverLeg](WeakUnits/RecoverLeg.lean) recovers a natural weak
transformation from any vertical nerve homotopy of relative
endofunctors when identities are weak. [GeneralSection](WeakUnits/GeneralSection.lean)
adds a fifth leg identifying this construction with the general nerve.
[SectionConsequences](WeakUnits/SectionConsequences.lean) applies the
global comparison to the full subcategory defined by `HomComparison`.
[RecursiveSection](WeakUnits/RecursiveSection.lean) identifies that
subcategory of coherent objects with the recursive source category.
For the other composite, fix a small diagram A. [JointIndexSite](WeakUnits/JointIndexSite.lean)
puts the diagram and shape variables in a single site with a terminal
object. [JointIndexFree](WeakUnits/JointIndexFree.lean) tests injectivity
at each index using free diagrams. [JointPureModel](WeakUnits/JointPureModel.lean)
then constructs a common replacement on the pure site.
[JointComparison](WeakUnits/JointComparison.lean) transports the
realization–section chain through maps into the fibrant replacement.
[RealizationLabels](WeakUnits/RealizationLabels.lean) reads off strict
natural labels for both diagrams.

[ClassifiedGlobes](WeakUnits/ClassifiedGlobes.lean) identifies the
fibre at any parallel pair with the fibre over its complete boundary,
including pairs with no filler. [ClassifiedTransfer](WeakUnits/ClassifiedTransfer.lean)
and [ClassifiedPure](WeakUnits/ClassifiedPure.lean) preserve the labels
of components through comparisons of fibrant diagrams and restriction
to the pure site. [ClassifiedSuspension](WeakUnits/ClassifiedSuspension.lean)
computes the same strict fibre in a hom object. Iterating this argument
with the four hom comparisons in [FourClassifications](WeakUnits/FourClassifications.lean)
proves coverage over prescribed boundaries and uniqueness in dimension
four. Thus [ModelDiagram.realized_span](WeakUnits/RealizedCoverage.lean)
gives a natural weak span from a third diagram to A and Q Real A without
any additional comparison hypotheses. Its choices are local to A.

[Ordinary](WeakUnits/Ordinary.lean) constructs the category of words
modulo the localization relations, with its universal property.
[Ordinary.ordinary_comparison](WeakUnits/SpanCriterion.lean) uses relative
functors F and Q. On the source, each finite list of arrows has a zigzag
of objectwise weak comparisons from the identity to QF commuting on
that list. All objects receive comparisons, even those outside the list.
Intermediate diagrams on the selected arrows need no functor laws.
On the target a single zigzag for FQ must commute on all arrows.
These hypotheses give full faithfulness and essential surjectivity of
the induced functor. `Ordinary.ordinary_cospan` compares two ordinary
localizations via a common target.
[SmallDiagramTests](WeakUnits/SmallDiagramTests.lean) takes the full
subcategory indexed by the endpoints in the list, chooses one occurrence
per object, and uses singletons off that list. This proves
`SmallTests.ordinary` for the realization functor.

[Rezk](WeakUnits/Rezk.lean) constructs the relative bisimplicial nerve.
[NerveTests](WeakUnits/NerveTests.lean) identifies maps from a preorder
nerve to level k with diagrams on its product with [k]. Zigzags of
simplicial homotopies correspond to zigzags of weak transformations.
Diagram spans and a natural comparison then give bijections on test
classes. [NerveComparison](WeakUnits/NerveComparison.lean) proves
bijectivity on vertical components. [DiagramGridSpan](WeakUnits/DiagramGridSpan.lean)
applies the strict span to the product of two small preorders.
[CompositeTests](WeakUnits/CompositeTests.lean) transfers the result
along the additional natural comparisons. [OrdinaryFourComparison](WeakUnits/OrdinaryFourComparison.lean)
therefore gives equivalences of ordinary localizations, bijections on
all simplicial preorder test classes and bijections on vertical components
also for the four-fold and Tamsamani functors.

The following argument covers every sphere degree directly.

* [SelectedNerve](WeakUnits/SelectedNerve.lean) puts any small family
  of bisimplices in a diagram on a small full subcategory.
  [NerveLocalPaths](WeakUnits/NerveLocalPaths.lean) applies the strict
  comparison there. The homotopy on the target is global.
* [LargeCellTrees](WeakUnits/LargeCellTrees.lean) builds a free
  factorization using small tests. Every small family in the middle
  object has a small family of supporting simplices in the source.
  [SmallToLargeSections](WeakUnits/SmallToLargeSections.lean) extends
  the right lifting properties to arbitrary parameters by maximality.
* [VerticalResolution](WeakUnits/VerticalResolution.lean) factors the
  comparison followed by the unit of Kan replacement. The projection
  has a section. [FibreContraction](WeakUnits/FibreContraction.lean)
  straightens the homotopy to the section over the base and
  [SmallWeakEquivalence](WeakUnits/SmallWeakEquivalence.lean) gives
  lifting against every small monomorphism. This works with both
  variables present and after fixing any string degree.
* [PositiveClasses](WeakUnits/PositiveClasses.lean) proves bijectivity
  on relative simplicial homotopy classes for arbitrary prescribed
  boundary values from the original object. [BasedSpheres](WeakUnits/BasedSpheres.lean)
  specializes to a simplex and its whole boundary at a fixed basepoint.
  The resulting maps are independent of the chosen extension and
  preserve identities and composition. The theorems
  `realization_spheres`, `four_spheres` and `tam_spheres` in
  [SphericalComparison](WeakUnits/SphericalComparison.lean) concern
  the underlying sets. No group law or finite-poset approximation is
  needed for this proof.
* [LargeTransfer](Geometry/Geometry/LargeTransfer.lean) realizes the
  vertical simplicial sets of the large classifying diagrams before
  replacement. The small test objects suffice because
  [LargeKan](Geometry/Geometry/LargeKan.lean) constructs the lifts
  in the same universe as the singular target.
  [GroupEquivalence](Geometry/Geometry/GroupEquivalence.lean)
  shows that postcomposition on cubical representatives induces a group
  isomorphism in each positive degree. A collar of the cube handles
  basepoint change along arbitrary homotopies of maps.
  [ClassifyingSpaces](Geometry/Geometry/ClassifyingSpaces.lean)
  gives a homeomorphism on the spaces of path components, and
  isomorphisms at every basepoint on all positive homotopy groups.
  [ClassifyingComparisons](Geometry/Geometry/ClassifyingComparisons.lean)
  applies this to both functors of Theorem 1.2, Proposition 15.1 in
  every dimension and Corollary 15.2. The isomorphisms use the original
  maps on geometric realizations. The comparison with simplicial sphere
  classes in the core library is not required in this argument.

[LargeLocalization](WeakUnits/LargeLocalization.lean) constructs a
functorial reflection of large simplicial diagrams into fibrant objects
local with respect to any family of small inclusions. The unit induces
a trivial fibration on mapping simplicial sets into each such object.
[LocalEquivalences](WeakUnits/LocalEquivalences.lean) proves a mapping
criterion for the reflected map to have a vertical homotopy inverse.
[LocalMappingTest](WeakUnits/LocalMappingTest.lean) packages the small
family hypothesis, the Kan replacement square, the equivalence on powers
and the induced comparison between any two qualifying reflections.
These are the three statements in the classifying configuration.

[SegalPresentation](WeakUnits/SegalPresentation.lean) uses the inclusions
of the consecutive edges into each horizontal simplex and of a vertex
into the walking isomorphism. It proves both the complete Segal tests
and the universal mapping property. [CompletedNerves](WeakUnits/CompletedNerves.lean)
applies this construction to the large relative nerves.
[CompletedComparisons](WeakUnits/CompletedComparisons.lean) proves
vertical homotopy equivalences between the resulting complete Segal
spaces for Theorem 1.2, the two directions of Proposition 15.1 in every
dimension, and Corollary 15.2. In particular the maps commute with both
degeneracies and faces.

#### Restriction to functors inverting the weak arrows

The input for [RezkLocalization](WeakUnits/RezkLocalization.lean)
is a large locally small category with a marking containing the
identities. [HorizontalNerve](WeakUnits/HorizontalNerve.lean) includes
its ordinary nerve as the vertically constant strings. For a target
`Z`, the subspace of [inverting functors](WeakUnits/InvertingFunctors.lean)
consists of all components sending each marked edge to the component
of a degenerate edge. Restriction to the ordinary nerve is a trivial
fibration onto this subspace for **every complete Segal space** `Z`.
This holds both before reflection (`MG.relative`) and after reflection
(`MG.localization`). For the proof, [LocalizationMapping](WeakUnits/LocalizationMapping.lean)
first reduces to a statement about the interval. Insertion of constant
strings into the space of arrows in the identity components must have
a vertical homotopy inverse, naturally in the horizontal parameter.

* [HorizontalLifts](WeakUnits/HorizontalLifts.lean) and
  [LayerwiseBridge](WeakUnits/LayerwiseBridge.lean) assemble levelwise
  equivalences, keeping the common input fixed. The proof attaches
  horizontal simplices together with every inner parameter.
* [TwoDiagonals](WeakUnits/TwoDiagonals.lean) compares a third variable
  with either original variable. [ContractibleStrings](WeakUnits/ContractibleStrings.lean)
  reduces the comparison to an interval. [DiagonalBase](WeakUnits/DiagonalBase.lean)
  proves strict agreement on strings of length zero.
* [DiagonalContraction](WeakUnits/DiagonalContraction.lean) compares the
  two reindexings of a square grid via the minimum of its coordinates.
  [WeakArrows](WeakUnits/WeakArrows.lean) shows that the weak arrows
  are inverted. [RelativeNerveFamilies](WeakUnits/RelativeNerveFamilies.lean)
  proves extension and detection on families with arbitrary simplicial
  parameters. [MarkedRestriction](WeakUnits/MarkedRestriction.lean)
  upgrades them to a trivial fibration of mapping spaces.

[IntervalTheorem](WeakUnits/IntervalTheorem.lean) derives `Intervals Z`
from the complete Segal tests and a condition involving just horizontal
degrees zero and one. The latter condition, `Saturated Z`, asks that
source evaluation on the components of degenerate arrows be a trivial
fibration. [EdgeRetraction](WeakUnits/EdgeRetraction.lean) shows that
deleting the second vertex of any such edge is then a trivial fibration
on the corresponding subspace of strings. The proof uses the Segal
test to descend the spine once the edge is strictly degenerate.
[IntervalCellGlue](WeakUnits/IntervalCellGlue.lean) proves agreement on
overlaps, and [IntervalPrismLift](WeakUnits/IntervalPrismLift.lean)
attaches the prism simplices in decreasing order of their switching
vertices. This gives extension relative to a prescribed side and initial
face for every vertical parameter.

The proof of `MG.saturation` derives the condition on source evaluation
from the two complete Segal tests.

* [ForkRestriction](WeakUnits/ForkRestriction.lean) starts with a strictly
  degenerate first edge and the face omitting vertex one.
  [OuterFiltration](WeakUnits/OuterFiltration.lean) attaches simplices in
  pairs with their zeroth faces. [PinnedOuterHorn](WeakUnits/PinnedOuterHorn.lean)
  uses induction on dimension to prove the relative lifting property
  for the zeroth outer horn.
* [AlternatingRigidity](WeakUnits/AlternatingRigidity.lean) identifies
  the new simplices in each alternating binary string. This gives a
  filtration of the walking isomorphism starting with one directed edge.
  [WalkingExtension](WeakUnits/WalkingExtension.lean) applies the same
  outer horn argument with the entire vertical parameter retained.
* [VerticalCellTests](WeakUnits/VerticalCellTests.lean) reduces general
  lifting to parameter subcomplexes of simplices. Transport along paths
  extends the result to all identity components. The map from the
  walking-isomorphism mapping space to these edges is a trivial
  fibration by [WalkingComponents](WeakUnits/WalkingComponents.lean).
  Evaluation at the initial object is a homotopy equivalence by
  completeness, giving the required conclusion by cancellation.

#### Independence of the presentation

[LocalizationObjects](WeakUnits/LocalizationObjects.lean) defines
`MG.Presents i` for a map from the ordinary nerve into a complete Segal
space. It sends marked arrows to equivalences and induces a homotopy
equivalence on spaces of inverting functors into every complete Segal
target. The completed relative nerve has this property.
[LocalizationFactorization](WeakUnits/LocalizationFactorization.lean)
constructs induced maps on any such presentations and proves their
uniqueness up to homotopy. [LocalizationInvariance](WeakUnits/LocalizationInvariance.lean)
detects invertibility of each induced map by its action on spaces of
inverting functors.

[LocalizationComparisons](WeakUnits/LocalizationComparisons.lean)
applies the criterion to the actual relative functors. Theorems
`MG.strict_theta` and `MG.strict_four` compare strict sources with the
two complete targets of Theorem 1.2. Theorems `MG.tamsamani` and
`MG.discretization` cover both directions of Proposition 15.1 in all
dimensions. Theorem `MG.corollary` is the composite in Corollary 15.2.
In each case the identity markings are proved in
[LocalizationIdentities](WeakUnits/LocalizationIdentities.lean).

[UniversalChallenge](UniversalChallenge.lean) states the extension
property directly with products of bisimplicial sets. It asks that each
marked edge extend to the two-object groupoid. [CoherentInversion](WeakUnits/CoherentInversion.lean)
identifies this with the identity-component criterion, and
[UniversalLifting](WeakUnits/UniversalLifting.lean) handles both the
relative nerve itself and its composite with any map satisfying the
relative extension test into the given complete target.

### Complete Θ spaces and complete n-fold Segal spaces

The comparison in this section uses the full simplex categories,
including the degeneracy operators. [FoldedSegal](WeakUnits/FoldedSegal.lean)
defines `Rect.Multi.Fold n` recursively. The diagram is injectively
fibrant. Its object row is homotopically constant, its Segal maps are
equivalences, the outer axis is complete, and its rows satisfy the inner
conditions. In dimension zero the condition is injective fibrancy on
the one-object category.

[RectangleDegeneracies](WeakUnits/RectangleDegeneracies.lean) classifies
the reduced arrows out of a uniform shape. [FullRestriction](WeakUnits/FullRestriction.lean)
uses this classification to commute the right extension with omission
of degeneracies. [GlobularCounit](WeakUnits/GlobularCounit.lean) and
[FullCounit](WeakUnits/FullCounit.lean) prove recovery of each rectangular
value, even when the object row is only homotopically constant.
[CompleteRectangle](WeakUnits/CompleteRectangle.lean) proves the converse
after injective replacement. [InnerStrings](WeakUnits/InnerStrings.lean)
shows that extension in the inner directions preserves the outer Segal
condition by computing strings inside coherent limits.

[FoldComparison](WeakUnits/FoldComparison.lean) proves the comparison
in every finite dimension. One functor restricts along the rectangular
index and takes a functorial injective replacement. Its inverse is
given by right Kan extension. The unit and the evaluation from the
restriction of the extension are pointwise homotopy equivalences.
[AxisMorphisms](WeakUnits/AxisMorphisms.lean) proves naturality and
detection of equivalences. [FoldedLocalization](WeakUnits/FoldedLocalization.lean)
gives inverse ordinary localizations and vertical homotopies on the
relative bisimplicial nerves.

[RowBoundaryLift](WeakUnits/RowBoundaryLift.lean) proves the inner
injective lifting property of the map to all vertices of a row.
[TupleFibrant](WeakUnits/TupleFibrant.lean) gives the presheaf on each
fixed tuple. [TupleHoms](WeakUnits/TupleHoms.lean) identifies the
two-vertex fibres with the corresponding Θ homs up to pointwise
equivalence. [FoldedTruncation](WeakUnits/FoldedTruncation.lean) compares
the recursive condition on these fibres to the globe-boundary definition
of top truncation. The localization comparison restricts to these full
subcategories.

[FoldedSection](WeakUnits/FoldedSection.lean) constructs a recursive
strict model for a complete four-fold target with 0-truncated top homs.
It gives a direct pointwise equivalence from the rectangular model of
its realization to the target. The relative section and Dwyer–Kan
criterion also transfer. The opposite composite on strict sources
is compared on every small diagram as in §13.

### Testing units by strict translations (§14)

[PointTower](WeakUnits/PointTower.lean) and
[PointResolutions](WeakUnits/PointResolutions.lean) construct the point
resolutions through dimension three. Each lower positive layer is free
on one generator for each parallel pair. The top layer has one cell per
boundary. The maps to the point are equivalences and the marked cells
are exactly the loops. [MixedRecursion](WeakUnits/MixedRecursion.lean)
compares products of nerves from different towers. In particular the two
projections that discard a point resolution are weak equivalences.

For dimension zero [NativeZeroSelection](WeakUnits/NativeZeroSelection.lean)
reduces translation to two families of bijections. For dimension one
[OneIntrinsic](WeakUnits/OneIntrinsic.lean) uses the chosen identity
in the ordinary hom category. At dimension two, tensoring on the right
by a weak unit is fully faithful. Given a reduction of its square to
itself, [TensorReductionArrows](WeakUnits/TensorReductionArrows.lean)
constructs the unique arrows compatible with reductions of positive
words. They preserve both products. [TensorWords](WeakUnits/TensorWords.lean)
states the argument for lengths in any strictly associative semimonoidal
category. Index zero represents length one. [PureTwoSelector](WeakUnits/PureTwoSelector.lean)
works on the actual free layer and proves preservation of every mark.

[BinaryCriterion](WeakUnits/BinaryCriterion.lean) restricts a binary
operation to all pairs of fixed boundaries. The proof uses the comparison
on hom diagrams and density of the named vertices. At the last layer
[BinarySets](WeakUnits/BinarySets.lean) tests ordinary bijectivity.
[PureTwoCriterion](WeakUnits/PureTwoCriterion.lean) proves the existential
and universal forms of Proposition 14.2 for two-dimensional homs.
For the last case of Lemma 14.1 the proof uses an algebraic construction.
At a chosen object, the two-cell homs are ordinary categories with
three-cells as arrows. [EndFrameGenerator](WeakUnits/EndFrameGenerator.lean)
obtains a reduction of a weak unit's square and full faithfulness and
essential surjectivity of right translation from the two-dimensional
criterion. These are the inputs to the following construction.

* [TileActionPowers](WeakUnits/TileActionPowers.lean) assigns actions to
  positive powers. [TileLiftAfter](WeakUnits/TileLiftAfter.lean) extends a
  comparison evaluated at the unit to a family of comparisons compatible
  with the actions on both ends of a two-cell.
* [BalancedLaws](WeakUnits/BalancedLaws.lean) proves associativity and
  interchange for these families. [UniqueMatching](WeakUnits/UniqueMatching.lean)
  proves that parallel families have a unique compatible isomorphism.
  Uniqueness gives strict compatibility of these isomorphisms with
  both products. [TileSelector](WeakUnits/TileSelector.lean) states the
  resulting theorem for arbitrary positive word lengths.
* [BandLayer](WeakUnits/BandLayer.lean) evaluates the actual free
  two-dimensional layer. [TileFrameGenuine](WeakUnits/TileFrameGenuine.lean)
  excludes the auxiliary symbol for mismatched boundaries by composing
  with a reverse face and applying the loop condition.
  [EndFrameChoice](WeakUnits/EndFrameChoice.lean) constructs `choose3`,
  a strict marked selector at every object.

[ThreeIntrinsic](WeakUnits/ThreeIntrinsic.lean) proves Proposition 14.2
for three-dimensional homs with both quantifiers, on cells and on marked
maps. [CellCoordinates](WeakUnits/CellCoordinates.lean) and
[CellTests](WeakUnits/CellTests.lean) define the predicate on four layers
of cells using only the strict maps library.
[IntrinsicFour](WeakUnits/IntrinsicFour.lean) derives it from recursive
weak units. [IntrinsicRecovery](WeakUnits/IntrinsicRecovery.lean)
proves `intrinsic_iff` and `intrinsic_comparisons`.
[IntrinsicSection](WeakUnits/IntrinsicSection.lean) applies the tests
to the relative section, strict maps and their equivalences. No selector
is added to the data of a morphism.

### The two inverse functors after localization

[ReverseResolution](WeakUnits/ReverseResolution.lean) uses the global
homotopy on the target to reverse the small-diagram comparison on the
source. [PairedLocalization](WeakUnits/PairedLocalization.lean) proves
that pullback along the specified functors gives inverse maps, up to
homotopy, on the spaces of inverting functors into every complete Segal
space. [PairedPresentations](WeakUnits/PairedPresentations.lean) carries
the comparison over to arbitrary presentations of the localizations.
For ordinary categories [AdjointPair](WeakUnits/AdjointPair.lean)
supplies both triangle identities. [ReverseLocalization](WeakUnits/ReverseLocalization.lean)
and [LocalizedInverses](WeakUnits/LocalizedInverses.lean) combine the
conclusions. [PairedRealizations](WeakUnits/PairedRealizations.lean)
applies them to Θ₄, complete four-fold and Tamsamani models.

### The complete n-fold model (Proposition 15.1)

[CylinderTest](WeakUnits/CylinderTest.lean) and [KanMonos](WeakUnits/KanMonos.lean)
relate the mapping-space test to injective fibrancy.
[UnitComponents](WeakUnits/UnitComponents.lean) describes completeness
by families in the components of identities. [DirectRows](WeakUnits/DirectRows.lean)
uses the actual consecutive edges for the Segal map.
[DirectFold](WeakUnits/DirectFold.lean) imposes these conditions successively,
and [DirectHoms](WeakUnits/DirectHoms.lean) tests discreteness after
successive hom fibres. [DirectModels](WeakUnits/DirectModels.lean)
identifies this relative category with the one used in the construction.
[DirectComparison](WeakUnits/DirectComparison.lean) supplies both functors,
reflection of weak equivalences and the global natural comparisons.
[DirectRepresentative](WeakUnits/DirectRepresentative.lean) replaces a
zigzag at a fixed target by a single objectwise weak equivalence.

### The strict and Tamsamani models (Corollary 15.2)

[AlgebraicSource](WeakUnits/AlgebraicSource.lean) defines the relative
category of four-dimensional cell structures satisfying `Intrinsic`.
On each side the object comparison forgets only proofs. It leaves
every cell, strict map and weak equivalence unchanged.
[TupleModel](WeakUnits/TupleModel.lean) proves that the Tamsamani
definition by restriction to each tuple of objects gives precisely
the relative category defined by the full Segal maps.

[DiagramInverses](WeakUnits/DiagramInverses.lean) specifies two
relative functors with comparisons in opposite directions. For any
small relative category and any relative diagram of strict sources,
the diagram and its image under the composite are joined by a zigzag
of natural transformations through relative diagrams. Each component
is a Dwyer–Kan equivalence. On the Tamsamani side there is one zigzag
on the entire category. [DiagramRealization](WeakUnits/DiagramRealization.lean)
obtains both comparisons from the strict spans and the natural section.

The selected statements are
`Cells.Algebraic.corollary_diagrams` in
[AlgebraicComparison](WeakUnits/AlgebraicComparison.lean) and
`Tamsamani.Named.labelled_corollary` in
[DiscreteComparison](WeakUnits/DiscreteComparison.lean).
[DiagramLocalization](WeakUnits/DiagramLocalization.lean) uses the
two comparisons to obtain trivial fibrations after replacement of the
relative nerves and the universal test against all complete Segal
spaces. [DiagramIsomorphisms](WeakUnits/DiagramIsomorphisms.lean) and
[OrdinaryDiagramInverses](WeakUnits/OrdinaryDiagramInverses.lean)
deduce the equivalence on ordinary categories of fractions. The proof
places both finite words in a single small full subcategory, so their
arrows are compared using the same natural isomorphisms.
[CellwiseLocalization](WeakUnits/CellwiseLocalization.lean) applies
both deductions to the first theorem.

[NestedTamsamani](Geometry/Geometry/NestedTamsamani.lean) regroups the
outer axis using Mathlib's currying functor. It identifies the category
of admissible multisimplicial sets in degree n + 1 with a full
subcategory of simplicial objects in the preceding category by an
isomorphism of categories. [NestedDiscreteness](Geometry/Geometry/NestedDiscreteness.lean)
identifies the zero row with a constant set diagram. The remaining
condition is that the full Segal maps in [LayerSegalCriterion](Geometry/Geometry/LayerSegalCriterion.lean)
be equivalences in degree n. [TamsamaniBaseCategory](Geometry/Geometry/TamsamaniBaseCategory.lean)
starts the recursion with sets and bijections.

[SimplicialSpineLimit](Geometry/Geometry/SimplicialSpineLimit.lean)
uses a diagram with one vertex at each position, an edge for each
consecutive pair and both endpoint restrictions. In
[ModelSpineLimit](Geometry/Geometry/ModelSpineLimit.lean) the sum over
all tuples of the products of their homs is a limit of this diagram
in the preceding Tamsamani category. The comparison induced by the
universal property agrees with restriction to edges.
[NestedSegalPullbacks](Geometry/Geometry/NestedSegalPullbacks.lean)
characterizes admissibility using just a discrete zero row and the
Segal maps into these iterated pullbacks. The criterion works with
any choice of limits and includes lengths zero and one.

[RecursiveModelProducts](Geometry/Geometry/RecursiveModelProducts.lean)
constructs small products and the terminal object in the lower category.
[RecursiveHomPullback](Geometry/Geometry/RecursiveHomPullback.lean)
identifies a fibre over any tuple as the pullback along its global
element. In length one this gives the hom between two objects.
[RecursivePieceMaps](Geometry/Geometry/RecursivePieceMaps.lean) identifies
the induced map between these pullbacks with restriction to the tuple
fibre. [RecursiveHomCriterion](Geometry/Geometry/RecursiveHomCriterion.lean)
uses the lower equivalences of these maps together with essential
surjectivity on the ordinary truncation.

[RecursiveOrdinaryCategory](Geometry/Geometry/RecursiveOrdinaryCategory.lean)
places the ordinary truncation and its induced functor in Mathlib.
[RecursiveShadowHoms](Geometry/Geometry/RecursiveShadowHoms.lean)
identifies its arrows with the object classes of the hom pullback.
[RecursiveOrdinaryMaps](Geometry/Geometry/RecursiveOrdinaryMaps.lean)
proves naturality of that identification and characterizes equivalences
by essential surjectivity of the ordinary functor and lower equivalences
on the hom pullbacks.

[RecursiveProductPreservation](Geometry/Geometry/RecursiveProductPreservation.lean)
proves preservation of arbitrary small products by the object-class functor,
including the empty one. [RecursiveCoproducts](Geometry/Geometry/RecursiveCoproducts.lean)
constructs arbitrary small coproducts. Object equivalence respects the
summand label and restricts to the original relation in each summand.
[RecursiveCoproductPreservation](Geometry/Geometry/RecursiveCoproductPreservation.lean)
uses these facts to prove preservation of the coproduct cocones.

The step from finite to arbitrary small products uses the Segal
hypotheses on the factors. [TamObjectSteps](WeakUnits/TamObjectSteps.lean)
represents each object equivalence by a single pair of inverse
triangles in a recursive model. [TamProductClasses](WeakUnits/TamProductClasses.lean)
assembles simultaneous witnesses by induction on the dimension.
[TamSmallProducts](WeakUnits/TamSmallProducts.lean) proves closure of
these models and their equivalences under small products.
[RecursiveFamilyMaps](Geometry/Geometry/RecursiveFamilyMaps.lean)
proves naturality of the product and coproduct comparisons on classes.

[RecursiveSets](Geometry/Geometry/RecursiveSets.lean) takes sets and
bijections at zero. [RecursiveRelativeCategory](Geometry/Geometry/RecursiveRelativeCategory.lean)
uses simplicial objects of the preceding category, presented by its
multisimplicial sets. It defines the weak maps by essential surjectivity
and the induced maps on categorical hom pullbacks.
[RecursiveCoordinates](Geometry/Geometry/RecursiveCoordinates.lean)
gives strictly inverse relative functors between this description and
the multisimplicial set category on the product of simplex categories.

[RecursiveCompletion](Geometry/Geometry/RecursiveCompletion.lean)
identifies the comparison from recursive objects with the discrete
inclusion followed by unrestricted completion. Both functors detect
equivalences. [RecursiveGridImage](Geometry/Geometry/RecursiveGridImage.lean)
proves Proposition 15.1 for the recursive category and the full
subquasicategory cut out by the top hom condition.
[RecursiveCellComparison](Geometry/Geometry/RecursiveCellComparison.lean)
uses the cylinder realization on the cell source for Corollary 15.2.
The same relative functors give the comparison of universal
localizations and of ordinary localizations.

**The preceding category in Proposition 15.1.** [IteratedSpineMap](Geometry/Geometry/IteratedSpineMap.lean)
transports the actual multifork of consecutive edges and vertices
and computes its induced map. [IteratedSegalTest](Geometry/Geometry/IteratedSegalTest.lean)
transports the Segal condition. Only the limits for the displayed
strings are required. [Discrete objects](Geometry/Geometry/IteratedDiscreteObjects.lean)
at a successor stage are constant simplicial objects on discrete objects
of the preceding stage. This agrees with constancy on all axes after
flattening. [IteratedStageIsomorphism](Geometry/Geometry/IteratedStageIsomorphism.lean)
restricts an isomorphism to the full categories satisfying the tests.

[The recursive category](Geometry/Geometry/IteratedTamsamaniData.lean)
starts with sets and bijections. At a successor it takes simplicial
objects in the previous category with discrete degree zero and Segal maps
weak in that category. [The recursion](Geometry/Geometry/IteratedTamsamaniStep.lean)
uses all natural transformations and checks essential surjectivity and
weak equivalences on the hom objects at the preceding level.

[Recovery of the rows](Geometry/Geometry/IteratedRowIsomorphism.lean)
is natural in all simplicial operators and all transformations.
In the previous category the [tuple object](Geometry/Geometry/IteratedEndpointProduct.lean)
is a product of degree-zero rows. The [endpoint map](Geometry/Geometry/IteratedEndpointMaps.lean)
is determined by the vertex operators. Every [tuple fibre](Geometry/Geometry/IteratedTuplePullback.lean)
is a pullback, and the [hom map](Geometry/Geometry/IteratedHomPullback.lean)
is the unique map between the fibres lying over the given degree-one map.

[The object-class functor](Geometry/Geometry/IteratedClassFunctor.lean)
preserves small products and coproducts at every step. [Arrows in
the ordinary category](Geometry/Geometry/IteratedHomClasses.lean) are
the object classes of the preceding hom pullback, naturally in the map
of simplicial objects. The [next quotient](Geometry/Geometry/IteratedIsoClasses.lean)
is by isomorphism in this ordinary category and satisfies the quotient
universal property. At level zero it recovers the original set.

[Global elements](Geometry/Geometry/IteratedPoints.lean) of the actual
degree-zero object are in bijection with objects of the ordinary truncation.
The [map on these objects](Geometry/Geometry/IteratedObjectMap.lean) is
postcomposition by the degree-zero component.

[IteratedRelativeCategory](Geometry/Geometry/IteratedRelativeCategory.lean)
gives strictly inverse relative functors between these recursive objects
and the multisimplicial sets. [The inclusion](Geometry/Geometry/IteratedGridInclusion.lean)
flattens the given simplicial object one dimension at a time.
[Proposition 15.1](Geometry/Geometry/IteratedTamsamaniTheorem.lean) applies
to the recursion starting with sets. The forward functor is the discrete
inclusion followed by completion, and the target full subquasicategory
is specified by the iterated top hom condition.

[The common target](Geometry/Geometry/IteratedStrictComparison.lean)
is the complete four-fold model. [Corollary 15.2](Geometry/Geometry/IteratedTamsamaniCorollary.lean)
uses strict weakly unital enrichments and the fourth stage of this
recursion. The same pair of functors gives both equivalences of
localizations and commutes with the two realizations up to natural weak
zigzags. Over any small marked index a zigzag on the discrete side
is equivalent to a single strict DK span on the enriched side.

**Full images for the two recursive sources.** [EnrichedFullTarget](Geometry/Geometry/EnrichedFullTarget.lean) proves Theorem 1.2
for the chosen marked cylinder on strict enrichments. Its map from the
ordinary nerve localizes into the full subcategory cut out by the top
hom condition in any localization of the ambient complete models. It
also reflects equivalences there. [RecursiveGridTargets](Geometry/Geometry/RecursiveGridTargets.lean) and [IteratedThetaTarget](Geometry/Geometry/IteratedThetaTarget.lean) give the corresponding
statements for the iterated Tamsamani construction at every level.
At level four [IteratedCommonTarget](Geometry/Geometry/IteratedCommonTarget.lean) and [RecursiveCommonTheta](Geometry/Geometry/RecursiveCommonTheta.lean) compare the two realizations over each
target. By [CommonLocalizationMaps](Geometry/Geometry/CommonLocalizationMaps.lean) and [RecursiveTargetCompatibility](Geometry/Geometry/RecursiveTargetCompatibility.lean) a single equivalence of the two full images
intertwines both realizations. Compatibility with either one determines
its natural equivalence class.

The equivalence here is induced by rectangular restriction and its
inverse. In [RectangularUnits](Geometry/Geometry/RectangularUnits.lean) both functors act on the full subcategories of
arbitrary ambient localizations. The four squares in [RectangularRestrictions](Geometry/Geometry/RectangularRestrictions.lean) commute
by equality on the original nerves. [RectangularCharacterization](Geometry/Geometry/RectangularCharacterization.lean) shows that agreement with
the recursive realizations characterizes the induced maps in either
direction up to natural equivalence.

### The Tamsamani comparison (Proposition 15.1)

[Tamsamani.globular_H](WeakUnits/Tamsamani.lean) constructs a globular
subspace of an arbitrary multisimplicial space. Its horizontal vertex
restrictions are constant in later directions. The theorems
[zero_layers and factor_discrete](WeakUnits/TamsamaniProducts.lean)
characterize globularity by the recursive zero layers and give unique
factorization through H from every such source. The discrete construction
D takes vertical components of H. Given boundary lifting in each component
of every iterated tuple fibre in dimension zero,
[Tamsamani.left_lifting](WeakUnits/TamsamaniLifting.lean) proves
objectwise boundary lifting for H → D.

[Tuple fibres](WeakUnits/TamsamaniFibres.lean) give the recursive
decomposition. [TamsamaniSegal](WeakUnits/TamsamaniSegal.lean) derives
strict Segal bijections in dimension one from the fixed-tuple component
condition. [TamsamaniTransfer](WeakUnits/TamsamaniTransfer.lean) transfers
lifting of tuple Segal maps against **all** inner subpresheaf inclusions
to recursive coverage for D, with surjections on objects and bijections
at the bottom. [TamsamaniZero](WeakUnits/TamsamaniZero.lean) instantiates
the comparison for sets and simplicial zero-types, defined by componentwise
boundary filling with weak maps detected by π₀. It gives explicit vertical
homotopies on both relative nerves and an equivalence from the ordinary
localization of these zero-types to sets.

For every n the namespace `Tamsamani.Recursive.Essential` implements
[recursive diagrams](WeakUnits/TamRecDiagrams.lean) with discrete zero
layers and the full Segal maps. Sets are represented by spaces constant
up to isomorphism. The marking uses essential surjectivity. The
[ordinary truncation](WeakUnits/TamRecTruncation.lean) uses equivalence
classes in each hom. Degeneracies give the identity laws and tetrahedra
give associativity. [isomorphic and dk_criterion](WeakUnits/TamRecCriterion.lean)
identify the relation generated by inverse triangles with isomorphism
in this category and recover the ordinary essential surjectivity test
together with recursive hom equivalences.

The [intermediate comparison](WeakUnits/TamRecComparison.lean) factors
through H. For a complete n-fold diagram with truncated top homs,
[TamCompleteInput](WeakUnits/TamCompleteInput.lean) checks the tuple
and lifting hypotheses of that comparison.
[TamDiscretization](WeakUnits/TamDiscretization.lean) identifies the
equivalence test on these objects with the one after applying D.

In the other direction, [TamLevelUnit](WeakUnits/TamLevelUnit.lean)
iterates inner completion in each outer degree. The
[outer step](WeakUnits/OuterReindexing.lean) uses extension to theta
diagrams, completion, a pushout and injective replacement. Its
[comparison](WeakUnits/OuterUnitHoms.lean) covers the object components
and identifies the homs on the original objects. In
[TamTuplePullback](WeakUnits/TamTuplePullback.lean), the sum of the
fibres over tuples of original vertices is an actual pullback.
[TamTupleRestriction](WeakUnits/TamTupleRestriction.lean) restricts
the comparison to each tuple, with empty summands allowed.
[TamSpineTest](WeakUnits/TamSpineTest.lean) and
[TamOuterSegal](WeakUnits/TamOuterSegal.lean) recover the outer Segal
condition by testing those fibres and moving the base points.
[TamGlobularComparison](WeakUnits/TamGlobularComparison.lean) proves
the induction for globular inputs. [TamCompletionMaps](WeakUnits/TamCompletionMaps.lean)
proves preservation and reflection of equivalences.

The relative functor [realize](WeakUnits/TamRealization.lean) has
[discretize](WeakUnits/TamCompleteInput.lean) as inverse up to
[objectwise weak natural zigzags](WeakUnits/TamTwoSided.lean).
The maps of relative Rezk nerves have vertical homotopy inverses
natural in the horizontal degree. The same holds after precomposition
into any bisimplicial target and postcomposition from any bisimplicial
parameter. See [the exponential adjunction](WeakUnits/RezkAdjunction.lean)
and [all_targets](WeakUnits/TamNerveEquivalence.lean). This is a
comparison of presentations in the Rezk model. No separate theorem
identifying this model with a different construction of infinity
categorical localization is assumed in the proofs.

## The ten statements in comparator/core.json

### From planar supports to schedules

1. [Planar.simultaneous_iff](WeakUnits/Planar.lean), Lemma 2.3.
   A partition of boxes has interval supports. Boxes above one gap lie on a
   wire chain, and each wire has positive width. Given a finite schedule, the
   existence of a schedule separating each pair of blocks individually is
   equivalent to a single blockwise schedule preserving all the old internal
   orders. Touching endpoints do not count as overlapping intervals. The
   proof orders the overlaps and expands a block order into a box order.
   [WireCriterion](WeakUnits/WireCriterion.lean) derives the schedule test
   from port graphs in a positive word calculus.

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
   The [orbit construction](WeakUnits/Orbit.lean) supplies these laws for
   paths of actual three-dimensional replacements.

### Unary padding and top composition

7. [Padding.null_loop](WeakUnits/Padding.lean), Lemma 10.3.
   In the projected cut model a cut records an ideal and an integer rank.
   A flag increases rank and cannot keep the same wire unchanged. Two
   changes of heights and a common predecessor trivialize transport around
   every loop of old cuts for every invertible local system on legal padded
   slices. The proof includes reverse traversals. Heights count multiples
   of the reserve and the protected stacks are projected away. The statement
   presupposes a frame with the displayed incidence constraints. The version
   on flags is proved below. The separate proof in
   [AllArmsPadding](WeakUnits/AllArmsPadding.lean) works directly with
   pure terms and the full labelled subdivision nerves, using the
   all-arms minimum of Lemma 10.3.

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
audit covers them. They supplement the fifty-two Comparator selections.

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
  The fixed-boundary theorem above supplies the strict Segal presheaf.
  The recursive proof in FamilyLaws derives the operations directly
  from this presheaf using the binary, triple and naturality formulas.
* [Span](WeakUnits/Span.lean) and [Naturality](WeakUnits/Naturality.lean)
  handle the graph of the comparison in Proposition 12.3. Transport on
  components compatible with all three binary faces preserves the induced
  products. A bijection on each globe fibre then gives a strict graph span
  with two bijective projections. The proof also covers changes of boundary
  labels. The construction on the pure site in §12 above proves the
  corresponding lifting and gluing statements for simplicial targets.
* [Obstruction](WeakUnits/Obstruction.lean) proves the groupoid criterion
  for extensions over a connected graph. A cone exists precisely when loop
  transport is trivial. Between two cones the compatible comparison is
  unique. The proof of `factorization` uses the padded transport theorem,
  assuming a flat padded diagram and a comparison with its restriction.
  The square example has an integer obstruction of period one. The simplicial
  criterion and its application to free layers are described under §9 above.
* [Translation](WeakUnits/Translation.lean) proves the selector-independence
  calculation of §14 in a category of maps, given a selector, invertible
  projections, idempotent translations and the realization triangles.
  [Examples](WeakUnits/Examples.lean) includes nonunique raw composites
  on positive boundaries and a multiplication with weak units and no strict
  left identity.
* [Localization](WeakUnits/Localization.lean) proves the group and transport
  argument of §13, including the loop correction in positive degrees. It
  takes free representatives, spans and a right comparison as inputs.
  The diagrams and the right comparison are constructed above. The
  direct lifting proof gives the sphere comparison independently.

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
