module
public import Proofs.field_volume_ratio_bound
import Proofs.height_volume_scaling
import Proofs.lattice_discriminant_bounds
import Proofs.step_projection_volume
import Proofs.complete_metric_smul_module
import Proofs.inner_product_identities

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space matrix_step_filtration_foundations

theorem martingale_type_via_monotone_linear_growth.distance_squared_upper_bound_field_valuation_galois {K : Type} [Field K] [Infinite K] {Λ : chain_threshold_structure K} {N : finite_strict_complete_distance.{0} K} (ξ : martingale_type_via_monotone_linear_growth Λ N)
    (x : OnePoint K) (Φ : N.F) {a₀ : ℝ≥0} (ha : 0 < a₀) :
    dist (ξ.support_pair x) Φ ^ 2 ≤ norm_from_origin Φ ^ 2 + norm_from_origin ξ ^ 2 - 2 * martingale_type_via_monotone_linear_growth.lipschitz_extension x (a₀ • Φ) ξ / a₀ := by
  have h1 := martingale_type_via_monotone_linear_growth.sup_norm_upper_bound (ξ := ξ) (s := x) (z := a₀ • Φ)
  rw [normed_smul_metric_space.inner_smul_left_nnreal] at h1
  have ha' : (0 : ℝ) < a₀ := ha
  have h2 : martingale_type_via_monotone_linear_growth.lipschitz_extension x (a₀ • Φ) ξ / a₀ ≤ inner_product_form Φ (ξ.support_pair x) := by
    rw [div_le_iff₀ ha']; linarith
  rw [normed_smul_metric_space.dist_sq_expansion_normed_cone_structure, martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3, normed_smul_metric_space.inner_symm_normed_cone_structure (ξ.support_pair x) Φ, mul_div_assoc]
  linarith

namespace reduction_data_field_valuation_galois
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : field_bridge_data 𝔽 O M P 𝔓} {ι : O →+* algebraic_closure_zmod P} {R : finite_strict_complete_distance.{0} (algebraic_closure_zmod P)}
  (Z : reduction_data_field_valuation_galois B ι R)

theorem bilinear_form_lower_bound_scaled_section_coefficient_bounds {k : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k) (hk : 2 ≤ k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀) (a₀ : ℝ≥0)
    {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1) {x : OnePoint (algebraic_closure_zmod P)} (hgx : g.map ι = matrix_from_fin3 x)
    (hoff : D.twisted_all_steps_in_complement (matrix_to_pair (toF g))) {q : ℕ} (hq : 2 * (R₀ + 3) ≤ q) {Or : ℝ} (hOr : Z.integrated D.mk_step_function_data x q ≤ Or)
    {Φ : R.F} {e₁ : ℝ} (he : dist (Z.field_map ((k : ℝ≥0)⁻¹ • D.mk_step_function_data.support_pair (matrix_to_pair (toF g)))) (a₀ • Φ) ≤ e₁)
    {t : ℝ≥0} (ht : t ≤ a₀) :
    t * (norm_from_origin (D.mk_step_function_data.support_pair (matrix_to_pair (toF g))) ^ 2 / k - Or - e₁ * norm_from_origin (Z.field_specialization_construction D.mk_step_function_data)) / ((k : ℝ) * a₀ ^ 2) ≤
      martingale_type_via_monotone_linear_growth.lipschitz_extension x (t • Φ) (Z.scaled_section_scaled_section_coefficient_bounds D.mk_step_function_data k a₀) := by
  have from_membership : 1 ≤ k := by omega
  have transition_matrix_existence : (k : ℝ≥0) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have h_k_le_d : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have det_bound_divisibility : (toF g : Matrix (Fin 2) (Fin 2) 𝔽).det ≠ 0 := by
    rw [show (toF g : Matrix (Fin 2) (Fin 2) 𝔽) = (algebraMap O 𝔽).mapMatrix g from rfl, ← RingHom.map_det, hg,
      map_one]
    exact one_ne_zero
  have hct := dual_norm_bound D hk det_bound_divisibility hoff (k : ℝ≥0) (by push_cast; linarith) transition_matrix_existence D.mk_step_function_data
  rw [step_function_structure_matrix_step_filtration_foundations.self_discriminant_is_square (c := D.mk_step_function_data) hoff.1, NNReal.coe_natCast] at hct
  have hI := D.bound_at_infinity hoff.1
  have h_matrix_eq : (D.total_rank_sum : ℝ) ≤ k * R₀ := by
    have : D.total_rank_sum ≤ k * R₀ := by
      unfold matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum
      calc ∑ v, D.R v ≤ ∑ _v : Fin k, R₀ := Finset.sum_le_sum fun v _ => hR v
        _ = k * R₀ := by simp
    exact_mod_cast this
  have hinv : ((k : ℝ≥0)⁻¹ : ℝ≥0) ≠ 0 := inv_ne_zero transition_matrix_existence
  have hlo : ((k : ℝ≥0)⁻¹ • D.mk_step_function_data.support_pair (matrix_to_pair (toF g))).step (-((R₀ + 1 : ℕ) : ℝ)) = ⊤ := by
    rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply hinv]
    apply top_unique
    rw [← hI.2.1]
    apply (D.mk_step_function_data.support_pair (matrix_to_pair (toF g))).anti
    rw [NNReal.coe_inv, NNReal.coe_natCast, div_inv_eq_mul]
    push_cast
    nlinarith
  have hhi : ((k : ℝ≥0)⁻¹ • D.mk_step_function_data.support_pair (matrix_to_pair (toF g))).step ((R₀ + 1 : ℕ) : ℝ) = ⊥ := by
    rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply hinv]
    apply bot_unique
    rw [← hI.2.2]
    apply (D.mk_step_function_data.support_pair (matrix_to_pair (toF g))).anti
    rw [NNReal.coe_inv, NNReal.coe_natCast, div_inv_eq_mul]
    push_cast
    have : (1 : ℝ) ≤ k := by exact_mod_cast from_membership
    nlinarith
  have h_main_bound_3 := Z.coefficient_bound_step_function D.mk_step_function_data hg hgx hlo hhi (q := q) (by omega)
  have hlip := martingale_type_via_monotone_linear_growth.sup_norm_lipschitz_z (ξ := Z.field_specialization_construction D.mk_step_function_data) (s := x)
    (z := Z.field_map ((k : ℝ≥0)⁻¹ • D.mk_step_function_data.support_pair (matrix_to_pair (toF g)))) (z' := a₀ • Φ)
  have hn := normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 (Z.field_specialization_construction D.mk_step_function_data)
  have h5 := mul_le_mul_of_nonneg_right he hn
  have hA : norm_from_origin (D.mk_step_function_data.support_pair (matrix_to_pair (toF g))) ^ 2 / k - Or - e₁ * norm_from_origin (Z.field_specialization_construction D.mk_step_function_data) ≤
      martingale_type_via_monotone_linear_growth.lipschitz_extension x (a₀ • Φ) (Z.field_specialization_construction D.mk_step_function_data) := by linarith
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ a₀ by simp) with ha | ha
  · have height_of_finite_family_nonneg : t = 0 := le_antisymm (by rw [ha]; exact ht) (by simp)
    subst height_of_finite_family_nonneg
    rw [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, martingale_type_via_monotone_linear_growth.eval_at_zero_is_zero_evaluation_continuity_lipschitz]
    simp
  · have ha' : (0 : ℝ) < a₀ := ha
    set s : ℝ≥0 := t / a₀ with hs
    have hs1 : s ≤ 1 := div_le_one_of_le₀ ht (by simp)
    have h_sum_bound_22 : katet_metric_space.convex_comb_preserved (0 : R.F) (a₀ • Φ) (s : ℝ) = t • Φ := by
      rw [normed_smul_metric_space.inner_product_identities.geodesic_from_zero _ hs1, smul_smul, hs, div_mul_cancel₀ t ha.ne']
    have h_product_result := martingale_type_via_monotone_linear_growth.sup_norm_continuous (ξ := Z.scaled_section_scaled_section_coefficient_bounds D.mk_step_function_data k a₀) (s := x) 0 (a₀ • Φ) (s : ℝ)
      ⟨s.2, by exact_mod_cast hs1⟩
    simp only at h_product_result
    rw [h_sum_bound_22, martingale_type_via_monotone_linear_growth.eval_at_zero_is_zero_evaluation_continuity_lipschitz, mul_zero, zero_add, Z.scaled_section_pairing] at h_product_result
    have h_rs_bound : (s : ℝ) = t / a₀ := by rw [hs, NNReal.coe_div]
    rw [h_rs_bound] at h_product_result
    have hka : (0 : ℝ) < k * a₀ := mul_pos h_k_le_d ha'
    calc (t : ℝ) * (norm_from_origin (D.mk_step_function_data.support_pair (matrix_to_pair (toF g))) ^ 2 / k - Or - e₁ * norm_from_origin (Z.field_specialization_construction D.mk_step_function_data)) / (k * a₀ ^ 2)
        = (t / a₀) * ((norm_from_origin (D.mk_step_function_data.support_pair (matrix_to_pair (toF g))) ^ 2 / k - Or - e₁ * norm_from_origin (Z.field_specialization_construction D.mk_step_function_data)) /
            (k * a₀)) := by field_simp
      _ ≤ (t / a₀) * (martingale_type_via_monotone_linear_growth.lipschitz_extension x (a₀ • Φ) (Z.field_specialization_construction D.mk_step_function_data) / (k * a₀)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hA hka.le) (by positivity)
      _ ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension x (t • Φ) (Z.scaled_section_scaled_section_coefficient_bounds D.mk_step_function_data k a₀) := h_product_result

theorem distance_squared_upper_bound_refined {k : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k) (hk : 2 ≤ k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀)
    {a₀ : ℝ≥0} (ha : 0 < a₀) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1) {x : OnePoint (algebraic_closure_zmod P)}
    (hgx : g.map ι = matrix_from_fin3 x) (hoff : D.twisted_all_steps_in_complement (matrix_to_pair (toF g))) {q : ℕ} (hq : 2 * (R₀ + 3) ≤ q) {Or : ℝ}
    (hOr : Z.integrated D.mk_step_function_data x q ≤ Or) {Φ : R.F} {e₁ : ℝ}
    (he : dist (Z.field_map ((k : ℝ≥0)⁻¹ • D.mk_step_function_data.support_pair (matrix_to_pair (toF g)))) (a₀ • Φ) ≤ e₁) :
    dist ((Z.scaled_section_scaled_section_coefficient_bounds D.mk_step_function_data k a₀).support_pair x) Φ ^ 2 ≤ norm_from_origin Φ ^ 2 + norm_from_origin (Z.scaled_section_scaled_section_coefficient_bounds D.mk_step_function_data k a₀) ^ 2 -
      2 * ((norm_from_origin (D.mk_step_function_data.support_pair (matrix_to_pair (toF g))) ^ 2 / k - Or - e₁ * norm_from_origin (Z.field_specialization_construction D.mk_step_function_data)) / ((k : ℝ) * a₀ ^ 2)) := by
  have h := Z.bilinear_form_lower_bound_scaled_section_coefficient_bounds D hk hR a₀ hg hgx hoff hq hOr he (le_refl a₀)
  have h2 := martingale_type_via_monotone_linear_growth.distance_squared_upper_bound_field_valuation_galois (Z.scaled_section_scaled_section_coefficient_bounds D.mk_step_function_data k a₀) x Φ ha
  have ha' : (0 : ℝ) < a₀ := ha
  have h3 : (norm_from_origin (D.mk_step_function_data.support_pair (matrix_to_pair (toF g))) ^ 2 / k - Or - e₁ * norm_from_origin (Z.field_specialization_construction D.mk_step_function_data)) / ((k : ℝ) * a₀ ^ 2) ≤
      martingale_type_via_monotone_linear_growth.lipschitz_extension x (a₀ • Φ) (Z.scaled_section_scaled_section_coefficient_bounds D.mk_step_function_data k a₀) / a₀ := by
    rw [le_div_iff₀ ha']
    calc _ = (a₀ : ℝ) * (norm_from_origin (D.mk_step_function_data.support_pair (matrix_to_pair (toF g))) ^ 2 / k - Or - e₁ * norm_from_origin (Z.field_specialization_construction D.mk_step_function_data)) /
          ((k : ℝ) * a₀ ^ 2) := by ring
      _ ≤ _ := h
  rw [mul_div_assoc] at h2
  linarith

end reduction_data_field_valuation_galois

end additive_combinatorics_sieve.Field
