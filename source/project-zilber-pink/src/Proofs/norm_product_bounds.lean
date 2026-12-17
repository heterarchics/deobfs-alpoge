import Proofs.shimura_motivic_growth_conditions
import Proofs.spectral_gap_jacobian_bounds
import Proofs.rational_bounded_decomposition
import Proofs.root_integrality_bounds
import Proofs.imaginary_part_bound
import Proofs.parameter_relation_monotone
import Proofs.gram_matrix_trace_pairing
import Proofs.complex_lie_induction
import Proofs.automorphic_transfer_hypotheses_3

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.direct_sum_decomposition
open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework.S MvPolynomial
open automorphic_transfer_framework hiding separating_model_data
open matrix_quadratic_form_bounds (triplet_structure separating_model_data fin_g_coproduct symm_implies rational_theta_series filtration_pair all_valid_partitions_finset)
open theta_series_lie_algebra (co extended_siegel_domain at_5 delta_i coefficient_sum_type optional_ordered_pair)
open approximation_growth_bounds (E Le growth_param_conditions approximate_function le_one_of_le_enum le_R_implies_le_E)
open fast_growing_bounds_algebraic.B
variable {g M R : ℕ} {𝒯 : Finset (Finset (separating_model_data g M))}

theorem uniform_bound_product_norm (l : filtration_pair g M 𝒯) {U} (hU : U ∈ 𝒯) (m : ℕ) : ∃ K : ℝ, ∀ τ ∈ symm_implies g,
    (‖∏ c ∈ U, rational_theta_series M τ c‖ * ‖rational_theta_series M τ‖ ^ m) ^ 4 * (τ.map im).det ^ (4 ^ g + m) ≤ K := by
  choose K h using fun i => uniform_norm_bound_on_set l hU (isHomogeneous_X_pow (R := ℂ) i m)
  refine ⟨∑ i, |K i|, fun τ t => ?_⟩
  have : Nonempty (separating_model_data g M) := ⟨fun _ => ⟨0, l.1⟩⟩
  obtain ⟨i, e⟩ := Finite.exists_max fun i => ‖rational_theta_series M τ i‖
  rw [le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 e) (norm_le_pi_norm _ i)]
  simpa only [map_mul, map_prod, map_pow, eval_X, norm_mul, norm_pow] using (h i τ t).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |K i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
theorem factorial_bound_le (h : g ≤ R) (m : M ≤ R) : Le 20 R (8 * M ^ 2 * (Fintype.card (separating_model_data g M)).factorial) := by
  rw [show Fintype.card (separating_model_data g M) = M ^ (g + g) by simp]
  exact .mul (.mul .rational_num_bound (.pow (.le_of_le_R m) .rational_num_bound)) (.le_factorial (.pow (.le_of_le_R m) (.add (.le_of_le_R h) (.le_of_le_R h))))
theorem nonzero_and_bounded {b : ℕ} (h : g ≤ R) (m : b ≤ R) : theta_series_lie_algebra.height_bound_and_fiber_analysis.rho_commutes_with_smul g b ≠ 0 ∧ Le 30 R (theta_series_lie_algebra.height_bound_and_fiber_analysis.rho_commutes_with_smul g b) :=
  have c : ∀ {j}, Le j R b := .le_of_le_R m
  have f : Le 10 R ((1 + 2 * (b + 4 ^ g * b)) * b) := .mul (.add .rational_num_bound (.mul .rational_num_bound (.add c (.mul (.pow .rational_num_bound (.le_of_le_R h)) c)))) c
  ⟨by unfold theta_series_lie_algebra.height_bound_and_fiber_analysis.rho_commutes_with_smul; positivity,
    .add f.mono (.mul .rational_num_bound (.add (.add (.add .rational_num_bound (.mul .rational_num_bound (.add c c))) (.add .rational_num_bound (.mul .rational_num_bound c))) (.mul c (.add .rational_num_bound f.mono))))⟩
theorem product_of_ge_one_bounded_height_polynomials_and_eigenform_existence {ι : Type} (s : Finset ι) {f : ι → ℝ} (h : ∀ i, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i :=
  Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun i _ => h i

end diophantine_approximation_bounds_7.direct_sum_decomposition
