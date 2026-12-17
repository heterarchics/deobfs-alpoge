module

public import Proofs.cholesky_quadratic_forms
public import Proofs.block_matrix_construction

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3

open Matrix

theorem unimodular_integer_approximation {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) :
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧ satisfies_cholesky_decomposition (congruent_transform_matrix U Y) :=
  iterated_growth_bounds.entropy_decomposition_matrix_word_quotient_entropy_2.lll_decomposition_exists_lattice_reduction_congruence_2 g Y hY

end bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3
