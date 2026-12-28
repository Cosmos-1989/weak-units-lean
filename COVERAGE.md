# Reading the Lean development against the paper

The identifiers below follow [the first published version](https://hexagonmath.org/2612.01452v1)
([source and PDF](https://doi.org/10.5281/zenodo.25134091)). Each row links to a
declaration or to the construction from which the assertion follows. The
[Comparator configurations](README.md#reproduce-the-checks) select a smaller collection of
independently stated results. A successful kernel check verifies the Lean
statements with their stated hypotheses. The comparison with the informal
notions in the paper also requires reading the definitions.

## Models and conventions

* The ordinary nerves of strict categories use iterated wreath shapes. A
  weak target is represented by a fibrant complete Segal presheaf.
  The complete target and its 0-truncation condition are specified in
  [StrictThetaChallenge](StrictThetaChallenge.lean).
* The root package proves statements about simplicial sets and presheaves.
  The [geometry package](Geometry/Geometry.lean) transports results to
  mathlib categories, nerves, simplicial sets and topological spaces.
  Throughout this index, realization of a strict globular category means
  the marked positive nerve followed by unitalization and completion.
  Realization of a simplicial set means geometric realization.
* The intrinsic cell conditions quantify over selectors. A choice of a
  selector is never a field of an object of the relative category.

## Main theorems

| Result | Where to start | What to check |
| --- | --- | --- |
| Theorem 1.1 | [represent](WeakUnits/CellwiseRepresentation.lean), [joint](Geometry/Geometry/DirectThetaPresentation.lean), [presheaves](Geometry/Geometry/IntrinsicTargets.lean), [chosen representative](Geometry/Geometry/CylinderPresentationTheorems.lean), [sphere criterion](Geometry/Geometry/SphericalRepresentation.lean) | The representative is the value of the inverse relative functor. Both comparison maps, their inverse homotopies and the action on morphisms use this same object. |
| Theorem 1.2 | [strict_theta](WeakUnits/ThetaPresentation.lean), [theorem_1_2](Geometry/Geometry/IntrinsicLocalization.lean), [arbitrary models](Geometry/Geometry/IndependentTheorems.lean), [representation_and_localization](Geometry/Geometry/IntrinsicPresentation.lean), [cylinders](Geometry/Geometry/CylinderLocalization.lean), [fixed endpoints](Geometry/Geometry/CylinderAtEndpoints.lean), [diagram categories](Geometry/Geometry/CylinderFunctorCategories.lean), [strict transformations](Geometry/Geometry/CylinderDiagramMapping.lean) | The realization functor detects the recursive weak equivalences. Compare the two diagrams using the universal property of localization. See also §15. |
| Theorem 1.3 | [theorem_1_3](WeakUnits/ComputadSpecification.lean), [free skeleta](Geometry/Geometry/FreeTowerPushouts.lean), [comparison](Geometry/Geometry/UniversalAmalgamation.lean), [invariance](Geometry/Geometry/HomotopyAmalgamation.lean), [realization](Geometry/Geometry/GeometricPasting.lean) | The two faces fix each attaching map. The Mathlib coproduct and pushout give the same comparison for every free solution. Check monicity, the mapping tests, homotopy invariance and the realized comparison. |

## Pasting and subdivision

| Result | Where to start | What to check |
| --- | --- | --- |
| Lemma 2.1 | [lemma_2_1](WeakUnits/PortClassification.lean) | Read `Classification` for the adjacent swaps, the linear extensions and rigidity with ordered ports. |
| Lemma 2.2 | [lemma_2_2](WeakUnits/ContractionCriterion.lean) | A named family admits a unique context exactly under the occurrence, disjointness and acyclicity tests. The one-hole case fixes the occurrence. |
| Lemma 2.3 | [lemma_2_3](WeakUnits/TwoHoleContexts.lean) | The input consists of the individual full occurrences and their pairwise compatibility. |
| Lemma 3.1 | [lemma_3_1](WeakUnits/BasedSquares.lean) | Paths carry both endpoints. The square and cube tests apply to specified occurrences. |
| Theorem 3.2 | [schedule](WeakUnits/RegisteredSchedule.lean), [based](Geometry/Geometry/OccurrenceHistories.lean), [exchange](Geometry/Geometry/OccurrenceExchange.lean), [decomposition](Geometry/Geometry/OccurrenceRefinement.lean) | The same events give the linear extensions, the swap at a specified position and the strict chains of proper lower sets. The factorization assertion assumes a nonidentity three-arrow. |
| Lemma 3.3 | [product_order](WeakUnits/RegisteredProduct.lean), [product](Geometry/Geometry/OccurrenceSums.lean), [within_trans](Geometry/Geometry/OccurrenceSlots.lean) | Both directions give disjoint sums. Substitution into a slot is an order embedding independent of the product expression. |
| Lemma 3.4 | [lemma_3_4](WeakUnits/FreeAntichains.lean) | The two-category on the enlarged generating graph maps in both directions, preserving operations and faces. |
| Lemma 4.1 | [lemma_4_1](Geometry/Geometry/UniversalSubdivisions.lean), [presentation_at](Geometry/Geometry/UniversalRanks.lean), [map_iff](Geometry/Geometry/UniversalRankMaps.lean) | The comparison is an isomorphism of categories over the bases. [Surviving blocks](Geometry/Geometry/SurvivingBlocks.lean) and [composition](Geometry/Geometry/BlockFunctoriality.lean) compute the top maps in dimension three. |
| Lemma 4.2 | [lemma_4_2](Geometry/Geometry/UniversalSubdivisions.lean), [the model categories](Geometry/Geometry/SubdivisionCategories.lean) | Take the punctured category and realize its comparison to the categorical join. The two namespaces treat two- and three-arrows. |
| Proposition 4.3 | [proposition_4_3](Geometry/Geometry/FreeFibreCategories.lean), [ambient version](Geometry/Geometry/AmbientCategories.lean) | The path, plane and volume cases use actual nondegenerate label categories. Keep the hypothesis excluding generators. |
| Lemma 5.1 | [lemma_5_1](Geometry/Geometry/ProperRestriction.lean) | The source is the union indexed by proper least supports, with the nonglobe hypothesis. |
| Lemma 5.2 | [lemma_5_2](WeakUnits/FreeCollapseTest.lean), [FreeDimensions](WeakUnits/FreeDimensions.lean) | The effective presentations provide collapse factorization, uniqueness and stability under factorization through a dimension-preserving map. |
| Lemma 6.1 | [lemma_6_1](Geometry/Geometry/ChosenBoundary.lean), [sum over parallel pairs](Geometry/Geometry/TopGlobeCoproduct.lean), [cell maps](Geometry/Geometry/PrescribedCellMaps.lean), [topological span](Geometry/Geometry/FixedBoundary.lean), [mapping formula](Geometry/Geometry/SkeletonMappingFormula.lean), [free skeleton](WeakUnits/FreeRestrictedCore.lean), [face pushout](Geometry/Geometry/ParallelFacePushout.lean), [converse](Geometry/Geometry/GeometricPairTest.lean), [all unit fibres](Geometry/Geometry/UnitFibreDetection.lean) | The chosen pullback is injectively fibrant and Segal. Its four-globe splits before truncation. The weak equivalence to a strict nerve uses 0-truncated top fibres. |

## Realization and recognition

| Result | Where to start | What to check |
| --- | --- | --- |
| Definition 7.1 | [definition_7_1](WeakUnits/DefinitionSeven.lean), [functoriality](WeakUnits/FunctorialMaps.lean), [composition](WeakUnits/CompositionTriangles.lean) | Recursive admissibility uses the two translations on realized hom objects. The composition maps compare to the projections of the strict product after realization. |
| Lemma 7.2 | [lemma_7_2](Geometry/Geometry/RectangularDerived.lean), [lemma_7_2_intrinsic](Geometry/Geometry/IntrinsicDensity.lean) | Test derived right Kan extension from the rectangles on both sites. Use the Segal hypothesis. |
| Lemma 7.3 | [lemma_7_3](Geometry/Geometry/WeakKanExtension.lean) | Check preservation of monomorphisms and the derived mapping test for ordinary left Kan extension. |
| Proposition 7.4 | [proposition_7_4](Geometry/Geometry/MarkedComparison.lean), [source and target actions](Geometry/Geometry/MarkedActions.lean), [naturality](Geometry/Geometry/MarkedNaturality.lean), [individual cylinders](Geometry/Geometry/IndividualCylinders.lean), [completed pushout](Geometry/Geometry/CylinderRealization.lean), [strict action](Geometry/Geometry/CylinderOnGenerators.lean), [family tests](Geometry/Geometry/CompleteFamilyComparison.lean), [natural row span](Geometry/Geometry/RowPresentation.lean), [recursive labels](Geometry/Geometry/CylinderRowsTheorem.lean) | The marked positive nerve uses every weak unit. Its unit is natural on strict maps. The comparisons use a complete Segal target. |
| Lemma 8.1 | [lemma_8_1](Geometry/Geometry/GeometricRecognition.lean), [globular version](WeakUnits/GlobularRecognition.lean) | Read the degree-zero clause separately. In positive dimensions, test components over each prescribed boundary and require bijectivity at the top. |

## Comparison of labellings

| Result | Where to start | What to check |
| --- | --- | --- |
| Lemma 9.1 | [lemma_9_1](Geometry/Geometry/PresentationSpaces.lean), [simplicial proof](WeakUnits/FreePresentations.lean) | For a nongenerator the punctured presentation nerve is connected. In dimension one it is contractible. |
| Lemma 9.2 | [lemma_9_2](Geometry/Geometry/FreeObstruction.lean), [obstruction](WeakUnits/FreeObstruction.lean) | `Presents T R` fixes the injective presentation of the restricted target. The tests for composites in degrees one, two and three have fibre bounds two, one and zero. |
| Lemma 10.1 | [lemma_10_1](Geometry/Geometry/PlanarPresentations.lean) | Separate disconnected diagrams, where the realized nerve is contractible, from connected diagrams, where the order is refinement of strings. |
| Example 10.2 | [example_10_2](Geometry/Geometry/SquarePadding.lean) | Powers of the displayed loop give an injection of the integers into the fundamental group before and after naming. The labelled padding kills the induced map. |
| Lemma 10.3 | [lemma_10_3](Geometry/Geometry/TopologicalPadding.lean), [all arms](WeakUnits/AllArmsPadding.lean) | For a connected diagram with at least two branches the same padding yields the nullhomotopy and the strict decrease for every proper factor. |
| Lemma 10.4 | [lemma_10_4](Geometry/Geometry/PlanarPresentations.lean) | The connected composite case with at most one branch gives a contractible nerve. |
| Lemma 11.1 | [lemma_11_1](WeakUnits/ChangeOnSubpresheaves.lean), [equivalence](WeakUnits/ChangingTwoCells.lean) | Change the generating two-cells with their boundaries fixed. The extension is transferred over the specified subpresheaf. |
| Theorem 11.2 | [theorem_11_2](Geometry/Geometry/TheoremEleven.lean), [simplicial proof](WeakUnits/TheoremEleven.lean) | The path over the generating globes is prescribed. Check both the whole pure nerve and a family closed under proper factors, under the rectangular comparison assumptions. |
| Lemma 12.1 | [lemma_12_1](Geometry/Geometry/NaturalExtensions.lean), [natural_on_rectangles](Geometry/Geometry/NaturalExtensions.lean), [pure diagram target](Geometry/Geometry/JointPureTarget.lean) | The target diagram is injectively fibrant. The second statement takes the comparison hypotheses directly on rectangles. |
| Lemma 12.2 | [lemma_12_2](Geometry/Geometry/BinaryFamilies.lean) | Specialize the binary shape to dimension four and any of the four directions. Its subobject contains the core and all sections of dimension at most three. |
| Proposition 12.3 | [proposition_12_3](WeakUnits/CellwiseSpan.lean), [pure site](Geometry/Geometry/StrictDiagramSpan.lean), [cell source](Geometry/Geometry/StrictSpanTheorem.lean), [after localization](Geometry/Geometry/SpanAfterLocalization.lean), [zigzag criterion](WeakUnits/RealizedDiagramSpans.lean), [cylinder criterion](Geometry/Geometry/CylinderDiagramPaths.lean) | Given the rectangular comparisons at each value, the same middle diagram gives both strict natural DK equivalences. The target diagram is injectively fibrant. The two labellings may use different presentations of each value. |
| Lemma 13.1 | [section_lemma](WeakUnits/SectionLemma.lean), [intrinsic section](WeakUnits/CellwiseSection.lean), [diagram representatives](Geometry/Geometry/CylinderDiagramSections.lean) | The relative functor on maps uses the strict lifts. Its realized values are related to the identity by a natural chain of weak equivalences. |

## Strict tests and localization

| Result | Where to start | What to check |
| --- | --- | --- |
| Lemma 14.1 | [lemma_14_1_model](WeakUnits/WalkingModel.lean), [all_arrows](WeakUnits/PointEvaluation.lean), [localizedPoint](Geometry/Geometry/LocalizedPoint.lean), [walking_terminal](Geometry/Geometry/TerminalWalkingPoint.lean) | Evaluation of maps out of the walking point admits a section in dimensions zero to three. In every finite dimension, the projection is a DK equivalence and the image of the walking point is terminal in any quasicategorical localization in the universe of the nerve. |
| Proposition 14.2 | [proposition_14_2_model](WeakUnits/NativeSelectorTheorem.lean), [proposition_14_2_cells](WeakUnits/CellSelectors.lean) | Assume the inner conditions. Both translations use actual strict products, the selector and the given composition. Existential and universal tests agree in dimensions one through four. |
| Proposition 15.1 | [proposition_15_1](Geometry/Geometry/LocalizationResults.lean), [proposition_15_1_full](Geometry/Geometry/FullGridTarget.lean), [proposition_15_1_target](Geometry/Geometry/FullPresentationTheorems.lean), [top hom tests](Geometry/Geometry/SphericalPresentations.lean) | The comparison with the full target of complete multifold Segal spaces uses the top truncation condition. The dimension is arbitrary. |
| Corollary 15.2 | [corollary_15_2](Geometry/Geometry/IntrinsicLocalization.lean), [corollary_15_2_quasi](Geometry/Geometry/QuasicategoryComparisons.lean), [ordinary localization](Geometry/Geometry/OrdinaryResults.lean), [corollary_15_2_target](Geometry/Geometry/CorollaryOverGrid.lean), [realization over the grid](Geometry/Geometry/CylinderTamsamani.lean), [relative functors](Geometry/Geometry/LocalizedFunctorEquivalence.lean) | Compare the strict and Tamsamani relative categories in dimension four. [universalQuasi](Geometry/Geometry/QuasiUniversalProperty.lean) tests restriction into arbitrary quasicategories. |

The first link in each row names a declaration in the indicated module.
The geometry audit checks these references against the imported Lean
environment. An index entry by itself gives no assurance of equivalence
between two mathematical formulations.
