module

public import Proofs.vojta_zmod_two_decomposition

@[expose] public section

open scoped NNReal

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K)

def single_step (B : partition_block) (ϱ : ℝ≥0) (y : W.M.F) : W.M.F := (y ⊞₂ ϱ • B.top W) ⊞₂ ϱ • B.tag_negate W

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds
