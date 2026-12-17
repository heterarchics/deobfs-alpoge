module
public import Proofs.interpolation_cocycle_bound
public import Proofs.orthogonal_pair_z_function
public import Proofs.step_submodule_rank_defects
import Proofs.normed_cone_bounds
import Proofs.reduction_map_monotonicity
import Proofs.reduction_map_commutes
import Proofs.height_volume_scaling
import Proofs.lattice_discriminant_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space matrix_step_filtration_foundations

theorem nonzero_det_implies_nonzero_map_field_valuation_galois {K : Type} [Field K] {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) :
    matrix_to_pair g ≠ 0 := by
  intro h0
  simp only [matrix_to_pair, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h0
  exact hg (by rw [Matrix.det_fin_two, h0.1, h0.2]; ring)

namespace reduction_data_field_valuation_galois
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : field_bridge_data 𝔽 O M P 𝔓} {ι : O →+* algebraic_closure_zmod P} {R : finite_strict_complete_distance.{0} (algebraic_closure_zmod P)}
  (Z : reduction_data_field_valuation_galois B ι R)

theorem dist_bound_scaled_diophantine_approx {k : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k) (hk : 2 ≤ k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀)
    {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1) {x : OnePoint (algebraic_closure_zmod P)} (hgx : g.map ι = one_point_matrix_matrix_step_filtration_foundations x)
    (hoff : D.bounded_prime_predicate (matrix_to_pair (toF g))) {q : ℕ} (hq : 2 * (R₀ + 3) ≤ q) :
    dist (Z.field_map ((k : ℝ≥0)⁻¹ • D.prime_power_vanishing.box_sum_over_finite_set (matrix_to_pair (toF g)))) ((k : ℝ≥0)⁻¹ • Z.filtration_from_basis D.prime_power_vanishing (matrix_to_pair (one_point_matrix_matrix_step_filtration_foundations x))) ^ 2 ≤
      2 * Z.integrated D.prime_power_vanishing x q / k := by
  have : Infinite 𝔽 := Infinite.of_injective (Nat.cast : ℕ → 𝔽) Nat.cast_injective
  have h_g_bound_2 : (toF (𝔽 := 𝔽) g).det ≠ 0 := by
    have h := (algebraMap O 𝔽).map_det g
    rw [hg, map_one] at h
    rw [show toF (𝔽 := 𝔽) g = (algebraMap O 𝔽).mapMatrix g from rfl, ← h]
    exact one_ne_zero
  have hd : (one_point_matrix_matrix_step_filtration_foundations x).det ≠ 0 := by rw [one_point_matrix_det_one_matrix_step_filtration_foundations_3]; exact one_ne_zero
  have hp0 : matrix_to_pair (toF (𝔽 := 𝔽) g) ≠ 0 := nonzero_det_implies_nonzero_map_field_valuation_galois h_g_bound_2
  have zero_character_bounded_denominator : matrix_to_pair (one_point_matrix_matrix_step_filtration_foundations x) ≠ 0 := nonzero_det_implies_nonzero_map_field_valuation_galois hd
  set H := D.prime_power_vanishing.box_sum_over_finite_set (matrix_to_pair (toF (𝔽 := 𝔽) g)) with hH
  set F := Z.filtration_from_basis D.prime_power_vanishing (matrix_to_pair (one_point_matrix_matrix_step_filtration_foundations x)) with hF
  have h_k_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have transition_matrix_existence : (k : ℝ≥0) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have h_inv_ne_zero : (k : ℝ≥0)⁻¹ ≠ 0 := inv_ne_zero transition_matrix_existence
  have h1 := dual_norm_bound D hk h_g_bound_2 hoff (k : ℝ≥0) (by push_cast; linarith) transition_matrix_existence D.prime_power_vanishing
  have almost_every := D.bound_at_infinity hp0
  have h_matrix_eq : (D.is_real_vector : ℝ) ≤ k * R₀ := by exact_mod_cast D_bounded_by_kR0 D hR
  have transfer_prop_a : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hs : ∀ a : ℝ, ((k : ℝ≥0)⁻¹ • H).step a = H.step (a * k) := by
    intro a
    rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply h_inv_ne_zero]
    congr 1
    simp [div_eq_mul_inv]
  have hlo : ((k : ℝ≥0)⁻¹ • H).step (-((R₀ + 1 : ℕ) : ℝ)) = ⊤ := by
    rw [hs]
    refine top_le_iff.1 ?_
    rw [← almost_every.2.1]
    apply H.anti
    push_cast
    nlinarith
  have hhi : ((k : ℝ≥0)⁻¹ • H).step ((R₀ + 1 : ℕ) : ℝ) = ⊥ := by
    rw [hs]
    refine le_bot_iff.1 ?_
    rw [← almost_every.2.2]
    apply H.anti
    push_cast
    nlinarith
  have h2 := Z.cocycle_bound_via_interpolation D.prime_power_vanishing hg hgx hlo hhi (q := q) (by omega)
  have h3 := step_function_structure_matrix_step_filtration_foundations.sup_norm_upper_bound hd (Z.field_construction_from_M D.prime_power_vanishing) (Z.field_map ((k : ℝ≥0)⁻¹ • H))
  have factorization_eq_2 : (Z.field_construction_from_M D.prime_power_vanishing).box_sum_over_finite_set (matrix_to_pair (one_point_matrix_matrix_step_filtration_foundations x)) = F := rfl
  rw [factorization_eq_2] at h3
  have h_cofinite_limit_eq : D.prime_power_vanishing.cofinite_limit_distance D.prime_power_vanishing = p_adic_norm_formula H ^ 2 := step_function_structure_matrix_step_filtration_foundations.self_discriminant_is_square D.prime_power_vanishing hp0
  have log_lead_exists : p_adic_norm_formula F ^ 2 = p_adic_norm_formula H ^ 2 := by
    rw [step_function_structure_entropy_decomposition_determinant.second_moment_as_integral, step_function_structure_entropy_decomposition_determinant.second_moment_as_integral, hF, Z.z_function_equality D.prime_power_vanishing zero_character_bounded_denominator hp0]
  have hny : p_adic_norm_formula (Z.field_map ((k : ℝ≥0)⁻¹ • H)) = p_adic_norm_formula ((k : ℝ≥0)⁻¹ • H) := (Z.map_preserves_lattice_configuration_box_element_3 _).2
  rw [normed_smul_metric_space.dist_sq_expansion_normed_cone_structure, hny, norm_smul_nnreal, norm_smul_nnreal, inner_smul_right_normed_cone_structure]
  rw [h_cofinite_limit_eq] at h1
  set y := Z.field_map ((k : ℝ≥0)⁻¹ • H)
  have orthogonality_condition : (((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (k : ℝ)⁻¹ := by push_cast; rfl
  rw [orthogonality_condition]
  have hf'_bound : (((k : ℝ≥0) : ℝ≥0) : ℝ) = (k : ℝ) := by push_cast; rfl
  rw [hf'_bound] at h1
  have hip : p_adic_norm_formula H ^ 2 / k - Z.integrated D.prime_power_vanishing x q ≤ fin_sum_inclusion y F := by linarith
  have degree_le_x : (k : ℝ)⁻¹ * k = 1 := inv_mul_cancel₀ h_k_pos.ne'
  have key : ((k : ℝ)⁻¹ * p_adic_norm_formula H) ^ 2 + ((k : ℝ)⁻¹ * p_adic_norm_formula F) ^ 2 - 2 * ((k : ℝ)⁻¹ * fin_sum_inclusion y F) =
      (k : ℝ)⁻¹ * (2 * (p_adic_norm_formula H ^ 2 / k - fin_sum_inclusion y F)) := by
    rw [mul_pow, mul_pow, log_lead_exists]; field_simp; ring
  rw [key]
  have hki : 0 < (k : ℝ)⁻¹ := inv_pos.2 h_k_pos
  calc (k : ℝ)⁻¹ * (2 * (p_adic_norm_formula H ^ 2 / k - fin_sum_inclusion y F)) ≤ (k : ℝ)⁻¹ * (2 * Z.integrated D.prime_power_vanishing x q) := by
        apply mul_le_mul_of_nonneg_left _ hki.le; linarith
    _ = 2 * Z.integrated D.prime_power_vanishing x q / k := by field_simp

end reduction_data_field_valuation_galois

end additive_combinatorics_sieve.Field
