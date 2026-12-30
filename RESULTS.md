# A guide to the numbered results

The numbering follows [the paper](https://hexagonmath.org/2612.01452v1).
For the main comparison, [`joint`](Geometry/Geometry/DirectThetaPresentation.lean)
puts the labels, the two functors, the representatives and both
localization maps in one statement. For the pasting theorem start
with the free tower in [`StrictNerveTheorem`](Geometry/Geometry/StrictNerveTheorem.lean).
For relative comparison read [`OnFree`](Geometry/Geometry/UniversalRelativeTheorem.lean)
together with [`Extensions`](Geometry/Geometry/IntrinsicPathSpaces.lean).

Each row points to a principal Lean declaration. Some conclusions use
several results. The [full index](COVERAGE.md) gives their qualified
names, hypotheses and supporting constructions. A short name used in
two namespaces in one file points to both cases.

The last column gives a related independent statement and says which
part it tests. All 37 rows have such a comparison. The scope varies by
result. The [alignment notes](formalization.yaml) record changes in
formulation. In particular, the diagram tests for localization,
the tower induction for Theorem 11.2 and the arrow tests for Lemma 12.1
are steps in the respective arguments. The geometric conclusions use
the additional proofs in the library.

| Result | Declaration | What to check | Independent test |
| --- | --- | --- | --- |
| Theorem 1.1 | [`theorem_1_1`](Geometry/Geometry/WreathRepresentationTest.lean) | A prescribed complete Θ₄-space has a recursive representative with inverse homotopies on Δ[1] exactly when each top fibre is 0-truncated. | [labelled realization and inverse laws](StrictThetaChallenge.lean) |
| Theorem 1.2 | [`marked_full`](Geometry/Geometry/WreathMarkedChoice.lean) | The same realization presents the full subcategory in any localization of all complete Θ₄-spaces. The proof detects DK on morphisms and identifies the essential image on objects. | [relative functors and diagram inverses](StrictThetaChallenge.lean) |
| Theorem 1.3 | [`theorem_1_3`](Geometry/Geometry/StrictNerveTheorem.lean) | For the three free stages the actual disks attach along both boundary faces. Check the nonempty path and full side conditions. | [free attachment tests](ComputadChallenge.lean) |
| Lemma 2.1 | [`lemma_2_1`](WeakUnits/PortClassification.lean) | Ordered ports determine the allowed swaps, linear extensions and rigidity. Typed readings also fix both external objects. | [port histories](WiresChallenge.lean) |
| Lemma 2.2 | [`simultaneous`](Geometry/Geometry/TypedContractionTheorem.lean) | Named occurrences have a unique simultaneous context precisely under disjointness and acyclicity after contraction. | [typed contexts](ContextsChallenge.lean) |
| Lemma 2.3 | [`lemma_2_3`](Geometry/Geometry/CliqueSubstitution.lean) | Pairwise compatible full occurrences admit a simultaneous context for the finite family. | [all subfamilies and fresh fillings](FlagChallenge.lean) |
| Lemma 3.1 | [`lemma_3_1`](WeakUnits/BasedSquares.lean) | Read paths modulo square swaps. A specified swap is unique and three compatible incidents determine one cube. | [squares and signed cubes](ReplacementsChallenge.lean) |
| Theorem 3.2 | [`chosen_order`](WeakUnits/ChosenHistoryOrder.lean) | Start with any history of the given three-cell. Its occurrences control the histories, adjacent exchanges and positive factor strings. The factorization clause concerns nonidentity cells. | [orders and positive factors](ReplacementsChallenge.lean) |
| Lemma 3.3 | [`lemma_3_3`](WeakUnits/StrictOccurrenceProducts.lean) | The two products below the top level give disjoint unions of event orders. The occurrence embeddings respect substitution. | [products and occurrence names](ProductsChallenge.lean) |
| Lemma 3.4 | [`lemma_3_4`](Geometry/Geometry/StrictDiscretePlane.lean) | Discrete histories and identities form the free positive two-category on the old generators and one extra face per three-generator. | [antichain classification](AntichainsChallenge.lean) |
| Lemma 4.1 | [`lemma_4_1`](Geometry/Geometry/StrictChartPartitions.lean) | In both dimensions the isomorphism over the base uses restriction to each finer slot and discards empty blocks. | [ordered partitions and restriction](PartitionChallenge.lean) |
| Lemma 4.2 | [`lemma_4_2`](Geometry/Geometry/StrictChartPartitions.lean) | After removing the globe the comparison realizes a homotopy equivalence to the join. An empty factor leaves the other factor. | [punctured diagram](JoinChallenge.lean) |
| Proposition 4.3 | [`proposition_4_3`](Geometry/Geometry/StrictComputadSubdivisionTheorem.lean) | Positive dimension and exclusion of generators imply contractibility of the realized punctured category. | [subdivision tests](ComputadChallenge.lean) |
| Lemma 5.1 | [`lemma_5_1`](Geometry/Geometry/ProperFaceTheorem.lean) | For a nonglobe, the subpresheaf supported on proper faces maps to the representable by a Segal equivalence. | [proper supports](SupportChallenge.lean) |
| Lemma 5.2 | [`lemma_5_2`](Geometry/Geometry/StrictCollapseCategory.lean) | For every four-dimensional test, [projection to the strict problem](Geometry/Geometry/AmbientCollapseTheorem.lean) identifies the entire factorization category and the initial collapse. The same collapse occurs on the first leg of every factorization through a dimension-preserving label. | [factorization and uniqueness](CollapseChallenge.lean), [projection comparison](ComputadChallenge.lean) |
| Lemma 6.1 | [`lemma_6_1`](Geometry/Geometry/FunctorialBoundaryTheorem.lean) | The [fixed-boundary pullback](Geometry/Geometry/KanBoundaryTheorem.lean) is Segal. For 0-truncated top fibres the strict four-category is functorial in labels and targets. Components over moving parallel pairs identify naturally with actual four-cells. | [pullback, components and naturality](FixedChallenge.lean), [descent to components](ComponentChallenge.lean) |
| Definition 7.1 | [`definition_7_1`](WeakUnits/DefinitionSeven.lean) | Recursive admissibility uses both translations on realized homs. The strict products must implement those two actions. | [recursive tests](WalkingPointChallenge.lean) |
| Lemma 7.2 | [`lemma_7_2_intrinsic`](Geometry/Geometry/IntrinsicDensity.lean) | Rectangles compute the derived right Kan extensions of Segal diagrams on both positive and pure sites. | [both slice maps](DensityChallenge.lean) |
| Lemma 7.3 | [`lemma_7_3`](Geometry/Geometry/WeakKanExtension.lean) | The ordinary left Kan extension preserves monomorphisms and computes the derived extension. | [arbitrary left Kan extension](DensityChallenge.lean) |
| Proposition 7.4 | [`proposition_7_4_coherent`](Geometry/Geometry/EnrichedSpaceComparisons.lean) | Mark every weak unit. The restriction maps and their composite form a coherent diagram in both localized variables. | [marked presentation](PositiveChallenge.lean) |
| Lemma 8.1 | [`lemma_8_1`](Geometry/Geometry/GeometricRecognition.lean) | The component tests over each fixed boundary detect a labelling that induces an equivalence. The top test is bijective, including degree zero for sets. | [recursive tests, units and the mapping space](RecognitionChallenge.lean) |
| Lemma 9.1 | [`lemma_9_1`](Geometry/Geometry/PresentationSpaces.lean) | The punctured pure presentation nerve of a nongenerator is path connected and is contractible in dimension one. The [converse](Geometry/Geometry/TopologicalRootCriterion.lean) detects generators by emptiness. | [binary coarsenings](RootsChallenge.lean) |
| Lemma 9.2 | [`from_replacement`](Geometry/Geometry/FreeTowerHomotopies.lean) | The prescribed maps and boundary homotopy determine an obstruction with path-space bounds 2, 1 and 0. In degree two, [four tests](Geometry/Geometry/FaceExtensionTest.lean) agree. | [loop fibre inclusion](LoopsChallenge.lean) |
| Lemma 10.1 | [`lemma_10_1`](Geometry/Geometry/PlanarPresentations.lean) | Disconnected diagrams have contractible punctured nerve. Connected diagrams reduce to vertical strings ordered by refinement. [Interval tables](WeakUnits/TableDichotomy.lean) describe both cases. | [graph and seams](SeamsChallenge.lean) |
| Example 10.2 | [`example_10_2`](Geometry/Geometry/RealizedSquareClass.lean) | The displayed square detects an infinite-order loop. Naming the occurrences preserves the class. | [typed cycle and boundaries](SquareChallenge.lean) |
| Lemma 10.3 | [`lemma_10_3`](Geometry/Geometry/RealizedPaddingTheorem.lean) | A connected word with at least two branches, even with repeated labels, admits a single padding that contracts both string and presentation maps and lowers the measure on every proper factor. | [port paths and common refinements](PaddingChallenge.lean) |
| Lemma 10.4 | [`lemma_10_4`](Geometry/Geometry/PlanarPresentations.lean) | For a connected composite with at most one branch the punctured nerve is contractible. | [least common refinements](TablesChallenge.lean) |
| Lemma 11.1 | [`lemma_11_1`](Geometry/Geometry/UniversalChangeTheorem.lean) | On any intermediate subfunctor the changed extension restores the original path with the lower path fixed. Equivalence on the first side suffices. | [change of generator values](TransportChallenge.lean) |
| Theorem 11.2 | [`theorem_11_2`](Geometry/Geometry/UniversalRelativeTheorem.lean) | For a free tower of height one, two or three, prescribe the path on the lower skeleton and generators. For two comparison labels, the space of extensions is contractible on the whole nerve and on each family closed under proper factors. The [class criterion](Geometry/Geometry/LocalizedComparisonTheorem.lean) applies to all representatives. | [tower induction and fixed fibres](RelativeChallenge.lean), [localized mapping classes](MappingChallenge.lean) |
| Lemma 12.1 | [`lemma_12_1`](Geometry/Geometry/UniversalNaturalTheorem.lean) | Generator-preserving diagrams give strict natural extensions into an injectively fibrant diagram of comparison targets, with contractible choices. The [diagram version](Geometry/Geometry/NaturalClassTheorem.lean) starts with arrows in a localization. | [arrowwise to natural extensions](NaturalChallenge.lean) |
| Lemma 12.2 | [`lemma_12_2`](Geometry/Geometry/InertBinaryTheorem.lean) | For the binary shape in each direction use the union of the Segal core and every lower-dimensional section. Take dimension four. | [region and lifting test](BinaryChallenge.lean) |
| Proposition 12.3 | [`proposition_12_3`](Geometry/Geometry/StrictDiagramSpan.lean) | Given two natural comparisons into the same fibrant diagram, the two legs of a single strict natural span are objectwise DK equivalences. The [localized criterion](Geometry/Geometry/DiagramImageTheorem.lean) needs only component tests on the two classes. | [zigzags and strict spans](StrictThetaChallenge.lean) |
| Lemma 13.1 | [`lemma_13_1`](WeakUnits/SingleThetaSection.lean) | The section and realization detect weak equivalences. Their target composite and the identity receive a single natural span of objectwise trivial fibrations. | [section with both lifting properties](StrictThetaChallenge.lean) |
| Lemma 14.1 | [`lemma_14_1_model`](WeakUnits/WalkingModel.lean) | Every object in dimensions zero through three is selected by a strict map from the walking point. | [existence of selectors](WalkingPointChallenge.lean) |
| Proposition 14.2 | [`proposition_14_2`](WeakUnits/EnrichedSelectorCriterion.lean) | Under the inner hypotheses, idempotence up to equivalence and the two DK translations characterize units. One selector and every selector give the same test. | [strict unit tests](WalkingPointChallenge.lean), [the two strict functors](ActionsChallenge.lean) |
| Proposition 15.1 | [`proposition_15_1`](Geometry/Geometry/IteratedTamsamaniTheorem.lean) | The iterated Tamsamani comparison in each finite dimension identifies the full image by 0-truncation of the top homs. | [relative functors and diagrams](FoldedChallenge.lean) |
| Corollary 15.2 | [`corollary_15_2`](Geometry/Geometry/IteratedWreathCorollary.lean) | The strict source and the recursive Tamsamani category have equivalent quasicategorical and ordinary localizations for any realization of the marked nerve. | [labelled diagram comparison](CorollaryChallenge.lean) |
