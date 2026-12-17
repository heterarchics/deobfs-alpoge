import Proofs.filtration_height_main_result
import Proofs.tower_exponent_height_bounds

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.paired_relation_structure
open entropy_decomposition_determinant MvPolynomial NumberField height_bound_monomial_system Module diophantine_approximation_main_3.filtration_height_bounds

private theorem ring_hom_commutes_with_tower_exponent_height_bounds_2 {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) {ι : Type} {s : ℕ} (z : ι → R)
    (U V : Fin s → R) : (fun l => σ (triple_sum_elim z U V l)) = triple_sum_elim (fun l => σ (z l)) (fun j => σ (U j)) fun j => σ (V j) := by
  funext l
  rcases l with l | j | j <;> rfl

private theorem ring_hom_commutes_with_tower_exponent_height_bounds_3 {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) {ι κ : Type} {s : ℕ}
    (ρ : κ → MvPolynomial ι R) (u : ℕ → ι) (m : Fin s → R) :
    (fun i => MvPolynomial.map σ (quadratic_aux_polynomial ρ u m i)) = quadratic_aux_polynomial (fun i => MvPolynomial.map σ (ρ i)) u fun j => σ (m j) := by
  funext i
  rcases i with i | j
  · simp [quadratic_aux_polynomial, map_rename]
  · simp [quadratic_aux_polynomial]

private theorem unit_product_implies_unit_factor {S : Type} [CommRing S] {s : ℕ} (f : Fin s → S) (h : IsUnit (∏ j, f j))
    (j : Fin s) : IsUnit (f j) := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j)] at h
  exact isUnit_of_mul_isUnit_left h

variable {e₀ : ℕ} (he : 1 ≤ e₀)
include he

open diophantine_approximation_main_3.filtration_height_bounds.geometric_height_bound_statements in
theorem logarithmic_bound_chain_2 :
  ∀ (F : Type) [Field F] [NumberField F] (B : ℕ → ℕ) (k : ℕ) (J : ℝ), 1 ≤ k →
    threshold_time e₀ (explicit_growth_bound B k) F ≤ J →
    2 ≤ number_field_height_bound_filtration_height_bounds F ∧ 0 < J ∧ threshold_time e₀ (B (degree_bound_sq_filtration_height_bounds k)) F ≤ 2 * J ∧
    (B (degree_bound_sq_filtration_height_bounds k) : ℝ) * Real.log (9 * number_field_height_bound_filtration_height_bounds F ^ 2) ≤ 2 * J ∧
    k * Real.log (9 * number_field_height_bound_filtration_height_bounds F ^ 2) ≤ J ∧ Real.log (9 * number_field_height_bound_filtration_height_bounds F) ≤ J / 4 := by
  intro F _ _ B k J hk left_kernel_of_one_minus_eps
  obtain ⟨hb, hmono, -, diag_conjugator_low_eigenvalue, -⟩ := error_term_basic_properties e₀ F
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have ha : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hβ : (0 : ℝ) ≤ B (degree_bound_sq_filtration_height_bounds k) := Nat.cast_nonneg _
  have hq : (explicit_growth_bound B k : ℝ) = 100 * (k : ℝ) ^ 2 * (B (degree_bound_sq_filtration_height_bounds k) + 1) := by
    simp only [explicit_growth_bound, degree_bound_sq_filtration_height_bounds]
    push_cast
    ring
  have integral_valued_implies_bounded_denominator : 100 * ((B (degree_bound_sq_filtration_height_bounds k) : ℝ) + 1) ≤ explicit_growth_bound B k := by
    rw [hq]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (B (degree_bound_sq_filtration_height_bounds k) : ℝ) + 1) (by nlinarith : (0 : ℝ) ≤ (k : ℝ) ^ 2 - 1)]
  have norm_inv_two_rat_le_one : 100 * (k : ℝ) ≤ explicit_growth_bound B k := by
    rw [hq]
    nlinarith [mul_nonneg (by nlinarith : (0 : ℝ) ≤ (k : ℝ) ^ 2) hβ]
  have h_norm_bound_20 := diag_conjugator_low_eigenvalue (explicit_growth_bound B k) 1 he
  rw [pow_one] at h_norm_bound_20
  have hab : 0 ≤ Real.log (finrank ℚ F) * normalized_log_discriminant_algebraic_number_theory_minkowski F := mul_nonneg ha hb
  have hP1 : 1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F ≤ (1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F) := by
    nlinarith
  have neg_j_tau_product : (explicit_growth_bound B k : ℝ) * (1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F) ≤ J := by
    linarith
  have h_pow_bound_3 : 100 * (1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F) ≤
      (explicit_growth_bound B k : ℝ) * (1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have j_squared_eq_neg_one : 0 < J := by linarith
  have hμ := discriminant_number_field_positive F
  have h_log_disc_identity := log_discriminant_number_field_identity F
  have h_log_two_nonneg : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have h_log_nine_le_eight : Real.log 9 ≤ 8 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9)
    linarith
  have hL : Real.log (9 * number_field_height_bound_filtration_height_bounds F ^ 2) ≤ 10 * (1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    nlinarith
  have complexification_tensor_lift_2 : Real.log (9 * number_field_height_bound_filtration_height_bounds F) ≤ 9 * (1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F) := by
    rw [Real.log_mul (by norm_num) hμ.ne']
    nlinarith
  refine ⟨?_, j_squared_eq_neg_one, ?_, ?_, ?_, by linarith⟩
  · have h1 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    have h2 : (1 : ℝ) ≤ Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) := Real.one_le_exp hb
    unfold number_field_height_bound_filtration_height_bounds
    nlinarith
  · have hle : B (degree_bound_sq_filtration_height_bounds k) ≤ explicit_growth_bound B k := by
      have : (B (degree_bound_sq_filtration_height_bounds k) : ℝ) ≤ explicit_growth_bound B k := by linarith
      exact_mod_cast this
    have := hmono _ _ hle
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hL hβ
    have h2 : 10 * (B (degree_bound_sq_filtration_height_bounds k) : ℝ) * (1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F) ≤
        (explicit_growth_bound B k : ℝ) * (1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hL (by linarith : (0 : ℝ) ≤ k)
    have h2 : 10 * (k : ℝ) * (1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F) ≤
        (explicit_growth_bound B k : ℝ) * (1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith

theorem transfer_tower_exponent_height_bounds (hE : bounded_approximation_property_algebraic_number_theory_minkowski) {n a : ℕ} {B : ℕ → ℕ} (hn : 0 < n) (hna : n ≤ a)
    (hB : parametric_property_implication (fun F _ _ ι κ _ _ => house_bound_reduction_property F ι κ) e₀ n (3 * a) B) :
    parametric_property_implication (fun F _ _ ι κ _ _ => nonzero_element_reduction_property F ι κ) e₀ n a (explicit_growth_bound B) := by
  intro F _ _ ι κ _ _ s k J hι hκ hsa hak left_kernel_of_one_minus_eps
  have hnk := hna.trans hak
  have hs := hsa.trans hak
  intro z ρ u g τ γ M hz hρ hu hM h_main_3
  have hk : 1 ≤ k := hn.trans_le hnk
  obtain ⟨-, j_squared_eq_neg_one, h_height_error_eq, hB', algebra_map_mem_2, galois_gl_finite_fiber_4⟩ := logarithmic_bound_chain_2 he F B k J hk left_kernel_of_one_minus_eps
  have approx_z_exists : ∀ j : Fin s, ∃ U V m : 𝓞 F, m * z (u j) = U * V ∧ m ≠ 0 ∧
      (∀ φ : F →+* ℂ, house (U : F) ≤ 3 * ‖φ U‖) ∧ local_height_weight (z (u j)) ≤ local_height_weight U ∧
      log_house U ≤ log_house (z (u j)) + Real.log (9 * number_field_height_bound_filtration_height_bounds F) ∧ log_house V ≤ log_house (z (u j)) + Real.log (9 * number_field_height_bound_filtration_height_bounds F) ∧
      log_house m ≤ Real.log (9 * number_field_height_bound_filtration_height_bounds F ^ 2) ∧ local_height_weight m ≤ Real.log (9 * number_field_height_bound_filtration_height_bounds F ^ 2) :=
    fun j => factorization_height_control_from_hypotheses (forall_implies_fractional_ideal_bound hE) house_and_log_bound_from_predicate_filtration_height_bounds_3 F (z (u j)) (hu j j.2).2.1
  choose U V m choose_property_x using approx_z_exists
  have h_log_le_sub_one_2 : k ≤ degree_bound_sq_filtration_height_bounds k := by unfold degree_bound_sq_filtration_height_bounds; nlinarith
  have three_k_le_deg_bound : 3 * k ≤ degree_bound_sq_filtration_height_bounds k := by unfold degree_bound_sq_filtration_height_bounds; nlinarith
  have triple_sum_card_le : Fintype.card (triple_sum_type ι s) ≤ 3 * a := by
    simp only [triple_sum_type, Fintype.card_sum, Fintype.card_fin]
    omega
  have h_card_pair_sum : Fintype.card (pair_sum_type κ s) ≤ 3 * a := by
    simp only [pair_sum_type, Fintype.card_sum, Fintype.card_fin]
    omega
  have hQ : B (degree_bound_sq_filtration_height_bounds k) ≤ explicit_growth_bound B k := by
    unfold explicit_growth_bound degree_bound_sq_filtration_height_bounds
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num) (pow_pos hk 2)))
  have log_height_upper_bound_height_bounds_and_monotonicity := height_bound_for_triple_sum_elimination F ι s J z u τ U V j_squared_eq_neg_one galois_gl_finite_fiber_4 hz fun j => ⟨(choose_property_x j).2.2.2.2.1, (choose_property_x j).2.2.2.2.2.1⟩
  have group_action_jet_smoothness := trivial_reflexive_eq_conclusion F ι κ s k (explicit_growth_bound B k) (B (degree_bound_sq_filtration_height_bounds k)) J z ρ u U V m hk hQ j_squared_eq_neg_one hρ fun j =>
    ⟨(choose_property_x j).1, (mul_le_mul_of_nonneg_left (choose_property_x j).2.2.2.2.2.2.1 (Nat.cast_nonneg _)).trans hB'⟩
  obtain ⟨hst, hM', h_height_bound_29⟩ := auxiliary_construction_property_filtration_height_bounds_3 F ι s k J z u g γ M U V m hk hs j_squared_eq_neg_one algebra_map_mem_2
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (hu j hj).2.2.2⟩) hM h_main_3
    fun j => ⟨(choose_property_x j).2.1, (choose_property_x j).2.2.1, (choose_property_x j).2.2.2.1, (choose_property_x j).2.2.2.2.2.2.2⟩
  obtain ⟨p, hp, σ, hunit, hkp, h_forall_b_y⟩ := hB F (triple_sum_type ι s) (pair_sum_type κ s) s (degree_bound_sq_filtration_height_bounds k) (2 * J) triple_sum_card_le h_card_pair_sum
    (by omega) (by omega) h_height_error_eq (triple_sum_elim z U V) (quadratic_aux_polynomial ρ u m) (variable_index_map_filtration_height_bounds u s) g (weight_function_triple τ)
    (fun j => γ j / 2) (M * ∏ j, m j) log_height_upper_bound_height_bounds_and_monotonicity group_action_jet_smoothness hst hM' h_height_bound_29
  rw [map_mul] at hunit
  refine ⟨p, hp, σ, isUnit_of_mul_isUnit_left hunit, lt_of_le_of_lt h_log_le_sub_one_2 hkp, ?_⟩
  rw [ring_hom_commutes_with_tower_exponent_height_bounds_2, ring_hom_commutes_with_tower_exponent_height_bounds_3] at h_forall_b_y
  refine filtration_evaluation_compatibility null_space_monotonicity_consequence filtration_scaling_compatibility_instance (filtration_under_index_map_theorem filtration_scaling_compatibility_instance evaluation_index_map_compatibility_filtration_height_bounds_2) opaque_valued_field_theorem evaluation_index_map_compatibility_filtration_height_bounds_2 main_result_15
    eval2_rename_witt_vector_compatibility_filtration_height_bounds_3 p ι κ n s k (degree_bound_sq_filtration_height_bounds k) (fun l => σ (z l)) (fun i => MvPolynomial.map σ (ρ i)) u g τ γ (fun j => σ (U j))
    (fun j => σ (V j)) (fun j => σ (m j)) hn three_k_le_deg_bound ?_ (fun j hj => (hu j hj).1) h_forall_b_y
  have H_product_rule : IsUnit (∏ j, σ (m j)) := by
    rw [← map_prod]
    exact isUnit_of_mul_isUnit_right hunit
  exact unit_product_implies_unit_factor _ H_product_rule

end bounded_height_framework.algebraic_number_theory_minkowski.paired_relation_structure
