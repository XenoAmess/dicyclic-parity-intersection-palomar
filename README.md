# Intersection limits and Gaussian products

Jin Xu · [Subgroup Permutability in Generalized Dicyclic Groups and Parity Limits](https://doi.org/10.5281/zenodo.25646228) · [ORCID](https://orcid.org/0009-0006-3097-0405)

Additional proof snapshot for preprint v1. These files extend the Lean proofs available in the original archive.

The Gaussian product identities include the exact comparison of the flag weights and the limiting law of the quotient intersection dimensions.

Lean 4.37.1 with Std. Run `lake build Solution` and `lake comparator --json`.
Solution contains complete proofs for the statements listed below.
Challenge contains only statements with placeholders and their underlying definitions.
The comparator checks the named types and the actual proofs. A preflight is separate from registration.
Jin Xu planned the research, participated in formalization and checked the results. OpenAI Codex assisted in mathematical reasoning, writing, Lean proofs, testing and statement preparation.

## Targets for comparison

### Groups

[Dicyclic.Inversion.Base.minus](Solution.lean#L635), [Dicyclic.Inversion.inner_sub](Solution.lean#L655), [Dicyclic.Inversion.squareSpan_base](Solution.lean#L852), [Dicyclic.Inversion.Projection.map_zero](Solution.lean#L923), [Dicyclic.Inversion.Projection.map_neg](Solution.lean#L926), [Dicyclic.Inversion.Projection.pre_base](Solution.lean#L937), [Dicyclic.Inversion.Projection.image_base](Solution.lean#L953), [Dicyclic.Inversion.Projection.label_eq_iff](Solution.lean#L1014), [Dicyclic.Inversion.Base.int_mem](Solution.lean#L1095), [Dicyclic.Inversion.Base.coset_eq_iff](Solution.lean#L1169), [Dicyclic.Inversion.Base.join](Solution.lean#L1184), [Dicyclic.Inversion.Base.left_in](Solution.lean#L1193), [Dicyclic.Inversion.Base.right_in](Solution.lean#L1196), [Dicyclic.Inversion.Base.join_le_iff](Solution.lean#L1199), [Dicyclic.Inversion.Base.project_add](Solution.lean#L1211), [Dicyclic.Inversion.Base.project_onto](Solution.lean#L1215), [Dicyclic.Inversion.Projection.extLabel_injective](Solution.lean#L1246), [Dicyclic.Inversion.Projection.extLabel_permutes_iff](Solution.lean#L1254), [Dicyclic.Inversion.Lattice.up](Solution.lean#L1358), [Dicyclic.Inversion.Lattice.Presentation.related_range](Solution.lean#L1384), [Dicyclic.Inversion.Lattice.Presentation.down](Solution.lean#L1430), [Dicyclic.Inversion.Lattice.inner_cyclic_iff](Solution.lean#L1649)

### Flags

[Dicyclic.Flags.move_base](Solution.lean#L2001), [Dicyclic.Flags.move_dbl](Solution.lean#L2017), [Dicyclic.Flags.move_soc](Solution.lean#L2027)

### GroupTypes

[Dicyclic.Types.prune](Solution.lean#L2146), [Dicyclic.Types.masks_cover](Solution.lean#L2180)

### FlagCount

[Dicyclic.Flags.outside](Solution.lean#L5094)

### Tails

[Dicyclic.Tails.q_pos](Solution.lean#L6196), [Dicyclic.Tails.P_pos](Solution.lean#L6244)

### Variation

[Dicyclic.Variation.outside](Solution.lean#L7676)

### GaussianProducts

[Dicyclic.GaussianProducts.pascal](Solution.lean#L8473), [Dicyclic.GaussianProducts.newton](Solution.lean#L8488), [Dicyclic.GaussianProducts.scaled](Solution.lean#L8506), [Dicyclic.GaussianProducts.product](Solution.lean#L8532), [Dicyclic.GaussianProducts.positive](Solution.lean#L8539), [Dicyclic.GaussianProducts.exponent](Solution.lean#L8551), [Dicyclic.GaussianProducts.numerator](Solution.lean#L8560), [Dicyclic.GaussianProducts.intersection](Solution.lean#L8575), [Dicyclic.GaussianProducts.flag](Solution.lean#L8604), [Dicyclic.GaussianProducts.inclusion](Solution.lean#L8620), [Dicyclic.GaussianProducts.superspace](Solution.lean#L8638), [Dicyclic.GaussianProducts.conditional](Solution.lean#L8657)

### IntersectionLimit

[Dicyclic.IntersectionLimit.weight](Solution.lean#L9106), [Dicyclic.IntersectionLimit.Range.indices](Solution.lean#L9128), [Dicyclic.IntersectionLimit.Range.inter](Solution.lean#L9135), [Dicyclic.IntersectionLimit.Range.norm](Solution.lean#L9141), [Dicyclic.IntersectionLimit.Range.bias_close](Solution.lean#L9151), [Dicyclic.IntersectionLimit.pi_shift_bound](Solution.lean#L9180), [Dicyclic.IntersectionLimit.Range.term_eq](Solution.lean#L9193), [Dicyclic.IntersectionLimit.Range.term_close](Solution.lean#L9200), [Dicyclic.IntersectionLimit.Range.test_close](Solution.lean#L9218), [Dicyclic.IntersectionLimit.Range.stable](Solution.lean#L9227), [Dicyclic.IntersectionLimit.summed](Solution.lean#L9240), [Dicyclic.IntersectionLimit.Range.variation](Solution.lean#L9250), [Dicyclic.IntersectionLimit.Range.atom_eq](Solution.lean#L9274), [Dicyclic.IntersectionLimit.Range.exact](Solution.lean#L9300), [Dicyclic.IntersectionLimit.Range.estimate](Solution.lean#L9313), [Dicyclic.IntersectionLimit.canonical](Solution.lean#L9321), [Dicyclic.IntersectionLimit.uniform_truncation](Solution.lean#L9325), [Dicyclic.IntersectionLimit.Range.uniform](Solution.lean#L9330), [Dicyclic.IntersectionLimit.regular](Solution.lean#L9336), [Dicyclic.IntersectionLimit.Expanding.match_limit](Solution.lean#L9350), [Dicyclic.IntersectionLimit.Expanding.regular](Solution.lean#L9359), [Dicyclic.IntersectionLimit.bounds](Solution.lean#L9376), [Dicyclic.IntersectionLimit.power_test](Solution.lean#L9390), [Dicyclic.IntersectionLimit.formula](Solution.lean#L9396), [Dicyclic.IntersectionLimit.R_bounds](Solution.lean#L9401), [Dicyclic.IntersectionLimit.R_zero](Solution.lean#L9415), [Dicyclic.IntersectionLimit.R_regular](Solution.lean#L9425), [Dicyclic.IntersectionLimit.Expanding.R_limit](Solution.lean#L9429), [Dicyclic.IntersectionLimit.Range.R_estimate](Solution.lean#L9434), [Dicyclic.IntersectionLimit.projected_range](Solution.lean#L9441), [Dicyclic.IntersectionLimit.shift](Solution.lean#L9451), [Dicyclic.IntersectionLimit.Range.shifted_estimate](Solution.lean#L9461), [Dicyclic.IntersectionLimit.projected_estimate](Solution.lean#L9469)

### MomentWeights

[Dicyclic.MomentWeights.Q_zero](Solution.lean#L9496), [Dicyclic.MomentWeights.Q_pos](Solution.lean#L9498), [Dicyclic.MomentWeights.Q_nn](Solution.lean#L9502), [Dicyclic.MomentWeights.Q_nat](Solution.lean#L9504), [Dicyclic.MomentWeights.Q_clear](Solution.lean#L9509), [Dicyclic.MomentWeights.Q_add](Solution.lean#L9512), [Dicyclic.MomentWeights.Q_sub](Solution.lean#L9525), [Dicyclic.MomentWeights.Q_neg](Solution.lean#L9531), [Dicyclic.MomentWeights.Q_pow](Solution.lean#L9534), [Dicyclic.MomentWeights.Q_mono](Solution.lean#L9541), [Dicyclic.MomentWeights.pair_pos](Solution.lean#L9568), [Dicyclic.MomentWeights.pair_nn](Solution.lean#L9572), [Dicyclic.MomentWeights.parity_even](Solution.lean#L9575), [Dicyclic.MomentWeights.exponent_exact](Solution.lean#L9578)

### FlagScale

[Dicyclic.FlagScale.scale_pos](Solution.lean#L9612), [Dicyclic.FlagScale.weight](Solution.lean#L9617), [Dicyclic.FlagScale.shifted](Solution.lean#L9629), [Dicyclic.FlagScale.gauss_as_Q](Solution.lean#L9646), [Dicyclic.FlagScale.one_flag](Solution.lean#L9659), [Dicyclic.FlagScale.level](Solution.lean#L9689)
