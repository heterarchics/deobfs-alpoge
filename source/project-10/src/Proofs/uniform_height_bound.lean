module
public import Proofs.galois_height_implication

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.Core
open bounded_height_framework

theorem opaque_core_theorem_concludes_uniform_height_bound {tower_height : ℕ → ℕ} (hM : existence_of_smoothness_bounded_height_framework_3) (hC : cover_property_bounded_height_framework tower_height)
    (homog_vanishing : approximation_property_core_diophantine_approximation) (h_ae_linear : approximation_implies_basis) (h_transfer_property : basis_implies_shifted_basis)
    (h_left_kernel_3 : bounded_height_framework.height_bound_implications.shift_invariance_bounds.derivation_height_bounds) (hAlg : bounded_height_framework.height_bound_implications.shift_invariance_bounds.hypotheses_imply_main_witt_vector_polynomial_idioms) (h_intro_29 : bounded_height_framework.height_bound_implications.shift_invariance_bounds.full_chain_implication_witt_vector_polynomial_idioms)
    (h_intro_var_35 : bounded_height_framework.height_bound_implications.shift_invariance_bounds.hypotheses_imply_height_witt_vector_polynomial_idioms) (h_entropy_bound_5 : core_existence_implies_galois_main)
    (h_intro_32 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], bounded_height_framework.height_bound_implications.bounded_pole_structure.witt_vector_weighted_frobenius p K)
    (h_vg_ne_zero : core_implication_b) (h_main_hypothesis_2 : parametric_bound_transfer) : diophantine_approximation_height_bounds.uniform_height_bound_exists_diophantine_approximation_height_bounds :=
  h_main_hypothesis_2 (h_vg_ne_zero h_intro_32 (h_entropy_bound_5 (h_intro_var_35 h_left_kernel_3 (h_intro_29 (core_property_from_smoothness_and_cover hM hC) (h_transfer_property (h_ae_linear homog_vanishing)) h_left_kernel_3 (hAlg h_left_kernel_3)))))

end bounded_height_framework.height_bound_implications.Core
