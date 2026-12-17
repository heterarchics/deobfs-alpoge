module

public import Proofs.bilinear_form_descent_bounds

@[expose] public section

noncomputable section

namespace spectral_character_approximation.matroid_extension

open entropy_decomposition_determinant entropy_decomposition_determinant.normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
open scoped NNReal

variable {𝔏 : Type*} [valued_complete_lattice 𝔏] {X : Type*} [MetricSpace X]

namespace retraction_structure

variable (S : retraction_structure 𝔏 X) {is_admissible_packing : Set (step_function_structure_entropy_decomposition_determinant 𝔏)} {Y : Finset (step_function_structure_entropy_decomposition_determinant 𝔏)} {P : Finset (step_function_structure_entropy_decomposition_determinant 𝔏 × step_function_structure_entropy_decomposition_determinant 𝔏)}
  {e ε κ r r' : ℝ} {Λ : X}

theorem add_closed_bilinear_lipschitz_and_group_action {y z : step_function_structure_entropy_decomposition_determinant 𝔏} (hy : is_zero_element y) (hz : is_zero_element z) : is_zero_element (y ⊞₂ z) := by
  unfold is_zero_element at *
  rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hy, hz, add_zero]

theorem zero_satisfies_property_descent_convergence : is_zero_element (0 : step_function_structure_entropy_decomposition_determinant 𝔏) := by
  unfold is_zero_element
  have h : (0 : step_function_structure_entropy_decomposition_determinant 𝔏) = (0 : ℝ≥0) • (0 : step_function_structure_entropy_decomposition_determinant 𝔏) := (normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3 _).symm
  rw [h, step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, NNReal.coe_zero, zero_mul]

theorem dist_zero_eq_norm_descent_convergence (y : step_function_structure_entropy_decomposition_determinant 𝔏) : dist 0 y = norm_from_origin y := by
  have h := normed_smul_metric_space.dist_op_right (0 : step_function_structure_entropy_decomposition_determinant 𝔏) y
  rwa [normed_smul_metric_space.midpoint_zero_left] at h

theorem weight_subadditive_binary (y z : step_function_structure_entropy_decomposition_determinant 𝔏) : norm_from_origin (y ⊞₂ z) ≤ norm_from_origin y + norm_from_origin z := by
  calc norm_from_origin (y ⊞₂ z) = dist 0 (y ⊞₂ z) := (dist_zero_eq_norm_descent_convergence _).symm
    _ ≤ dist 0 y + dist y (y ⊞₂ z) := dist_triangle _ _ _
    _ = norm_from_origin y + norm_from_origin z := by rw [dist_zero_eq_norm_descent_convergence, normed_smul_metric_space.dist_op_right]

theorem bilipschitz_bilinear_form {m m' : X} (hm : m ∈ S.Z) (hm' : m' ∈ S.Z) {y : step_function_structure_entropy_decomposition_determinant 𝔏} (hy : is_zero_element y) :
    |S.b y m - S.b y m'| ≤ norm_from_origin y * dist m m' := by
  have h := S.b_lipschitz m hm m' hm' y 0 hy zero_satisfies_property_descent_convergence
  rwa [S.prime_pl_coeff_zero m hm, S.prime_pl_coeff_zero m' hm', sub_zero, sub_zero, dist_comm,
    dist_zero_eq_norm_descent_convergence] at h

theorem R_maps_into_ball {z : step_function_structure_entropy_decomposition_determinant 𝔏} (hz : z ∈ is_admissible_packing) : S.R Λ z ∈ S.reachable_set_iterate is_admissible_packing Λ 2 :=
  Or.inl (Or.inr ⟨Λ, Set.mem_singleton Λ, z, hz, rfl⟩)

theorem double_R_maps_into_ball {w z : step_function_structure_entropy_decomposition_determinant 𝔏} (hw : w ∈ is_admissible_packing) (hz : z ∈ is_admissible_packing) :
    S.R (S.R Λ w) z ∈ S.reachable_set_iterate is_admissible_packing Λ 2 :=
  Or.inr ⟨S.R Λ w, Or.inr ⟨Λ, Set.mem_singleton Λ, w, hw, rfl⟩, z, hz, rfl⟩

theorem descent_target_property.R_composition_approximation (hΛ : Λ ∈ S.term_index_type) (hst : S.descent_target_property is_admissible_packing Y P e ε Λ) (hL : good_pair_set_condition Y P r)
    (normalized_cross_term : approximation_set_condition Y r' κ is_admissible_packing) {A : ℝ≥0} {y u w : step_function_structure_entropy_decomposition_determinant 𝔏} (hp : (y, A • u) ∈ P)
    (h_submodule_le : A • w ∈ is_admissible_packing) :
    dist (S.R Λ (A • (u ⊞₂ w))) (S.R (S.R Λ (A • w)) (A • u)) ≤ √(2 * (e + κ)) := by
  have au_in_y : A • u ∈ Y := (hL.2 _ hp).2.1
  have h_good_subset_2 : is_zero_element (A • u) := (hL.1 _ au_in_y).1
  obtain ⟨h_cross_term_4, h_cross_term, -, hip⟩ := normalized_cross_term _ h_submodule_le
  have h1 : S.defect_term Λ (A • u) (S.R Λ (A • w)) ≤ e := hst.degree_difference_bound _ (S.R_maps_into_ball h_submodule_le) _ au_in_y
  have h2 := hip _ au_in_y
  have h3 := neg_abs_le (inner_product_form (A • u) (A • w))
  have hd : S.negative_inner_sum Λ (A • u) (A • w) ≤ e + κ := by
    unfold negative_inner_sum
    linarith
  have h4 := S.dist_composition_bound hΛ h_good_subset_2 h_cross_term_4 h_cross_term
  rw [normed_smul_metric_space.smul_dist_add]
  exact (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))

theorem descent_target_property.sup_2 (hΛ : Λ ∈ S.term_index_type) (hst : S.descent_target_property is_admissible_packing Y P e ε Λ) (hL : good_pair_set_condition Y P r)
    (normalized_cross_term : approximation_set_condition Y r' κ is_admissible_packing) {y z : step_function_structure_entropy_decomposition_determinant 𝔏} (hy : y ∈ Y) (hz : is_zero_element z) (hzb : is_regular_point z)
    {t : ℝ≥0} (ht : 0 < t) (h_height_pair_u_one : t • z ∈ is_admissible_packing) {m : X} (hm : m ∈ S.Z) :
    S.defect_term Λ y m + S.defect_term Λ z m - dist Λ m ^ 2 / (2 * t) - (e + κ) ≤ S.defect_term Λ (y ⊞₂ z) m := by
  have hyc : is_zero_element y := (hL.1 y hy).1
  obtain ⟨-, -, -, hip⟩ := normalized_cross_term _ h_height_pair_u_one
  have h := S.moreau_envelope_inequality hΛ hyc hz hzb hm ht
  have hg : S.defect_term Λ y (S.R Λ (t • z)) ≤ e := hst.degree_difference_bound _ (S.R_maps_into_ball h_height_pair_u_one) y hy
  have hi := neg_abs_le (inner_product_form y (t • z))
  have norm_inv_two_i_complex_le_one := hip y hy
  have h_ih_result_2 : S.negative_inner_sum Λ y (t • z) ≤ e + κ := by
    unfold negative_inner_sum
    linarith
  linarith

theorem descent_target_property.birkhoff_bounded_difference (hΛ : Λ ∈ S.term_index_type) (hst : S.descent_target_property is_admissible_packing Y P e ε Λ) (hL : good_pair_set_condition Y P r)
    (normalized_cross_term : approximation_set_condition Y r' κ is_admissible_packing) {A : ℝ≥0} {y u w : step_function_structure_entropy_decomposition_determinant 𝔏} (hp : (y, A • u) ∈ P) (hu : is_zero_element u)
    (hw : is_zero_element w) (h_submodule_le : A • w ∈ is_admissible_packing) (hκ : 0 ≤ κ) :
    |S.defect_term Λ y (S.R Λ (A • (u ⊞₂ w))) - S.defect_term Λ y (S.R Λ (A • u))| ≤
      r * √(2 * (e + κ)) + ε := by
  have term_zhoazb : y ∈ Y := (hL.2 _ hp).1
  have au_in_y : A • u ∈ Y := (hL.2 _ hp).2.1
  obtain ⟨hyc, hyr⟩ := hL.1 _ term_zhoazb
  have h_good_subset_2 : is_zero_element (A • u) := (hL.1 _ au_in_y).1
  obtain ⟨h_cross_term_4, ⟨a, ha⟩, -, -⟩ := normalized_cross_term _ h_submodule_le
  have hμ : S.R Λ (A • w) ∈ S.term_index_type := S.cartan_closure Λ hΛ _ h_cross_term_4 a ha
  have hn : S.R Λ (A • (u ⊞₂ w)) ∈ S.Z := S.mem_z Λ hΛ _ (scalar_mul_preserves_regular (add_closed_bilinear_lipschitz_and_group_action hu hw) A)
  have h_measure_univ_ne_zero : S.R (S.R Λ (A • w)) (A • u) ∈ S.Z := S.mem_z _ hμ _ h_good_subset_2
  have hd := hst.R_composition_approximation S hΛ hL normalized_cross_term hp h_submodule_le
  have hlip := S.bilipschitz_bilinear_form hn h_measure_univ_ne_zero hyc
  have hr : 0 ≤ r := (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _).trans hyr
  have hm : norm_from_origin y * dist (S.R Λ (A • (u ⊞₂ w))) (S.R (S.R Λ (A • w)) (A • u)) ≤
      r * √(2 * (e + κ)) := mul_le_mul hyr hd dist_nonneg hr
  have hS2 : |S.b y (S.R (S.R Λ (A • w)) (A • u)) - S.b y (S.R Λ (A • u))| ≤ ε :=
    hst.b_shift_bound _ (S.R_maps_into_ball h_submodule_le) _ hp
  have h1 := abs_le.mp hlip
  have h2 := abs_le.mp hS2
  unfold defect_term
  rw [abs_le]
  constructor <;> linarith

theorem descent_target_property.comp_2 (hΛ : Λ ∈ S.term_index_type) (hst : S.descent_target_property is_admissible_packing Y P e ε Λ) (hL : good_pair_set_condition Y P r)
    (normalized_cross_term : approximation_set_condition Y r' κ is_admissible_packing) {A : ℝ≥0} {ρ : ℝ} {y u z w : step_function_structure_entropy_decomposition_determinant 𝔏} (hp : (y, A • u) ∈ P)
    (hu : is_zero_element u) (hz : is_zero_element z) (hzb : is_regular_point z) (hzρ : norm_from_origin z ≤ ρ) (hw : is_zero_element w)
    (h_norm_lt_rho : norm_from_origin w ≤ ρ) (h_submodule_le : A • w ∈ is_admissible_packing) {t : ℝ≥0} (ht : 0 < t) (h_height_pair_u_one : t • z ∈ is_admissible_packing)
    (he : e + 2 * κ ≤ 1) (hκ : 0 ≤ κ) :
    S.defect_term Λ (y ⊞₂ z) (S.R Λ (A • (u ⊞₂ w))) ≤
      S.defect_term Λ y (S.R Λ (A • u)) + S.defect_term Λ z (S.R Λ (A • (u ⊞₂ w))) +
        ((A * ρ + r) ^ 2 / (2 * t) + 4 * ε + 5 * r * √(r' + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ) + κ +
          (r + 2 * ρ) * √(2 * (e + κ))) := by
  have term_zhoazb : y ∈ Y := (hL.2 _ hp).1
  have au_in_y : A • u ∈ Y := (hL.2 _ hp).2.1
  obtain ⟨a', ha'⟩ : is_regular_point (A • u) := (hL.2 _ hp).2.2
  obtain ⟨hyc, hyr⟩ := hL.1 _ term_zhoazb
  obtain ⟨h_good_subset_2, h_l_result⟩ := hL.1 _ au_in_y
  obtain ⟨h_cross_term_4, ⟨a, ha⟩, -, h_cross_term_2⟩ := normalized_cross_term _ h_submodule_le
  obtain ⟨h_cross_term_3, ⟨c, hc⟩, cross_term_bound_2, h_cross_term_5⟩ := normalized_cross_term _ h_height_pair_u_one
  have hμ : S.R Λ (A • w) ∈ S.term_index_type := S.cartan_closure Λ hΛ _ h_cross_term_4 a ha
  have h_lambda_nonneg_2 : S.R (S.R Λ (A • w)) (A • u) ∈ S.term_index_type := S.cartan_closure _ hμ _ h_good_subset_2 a' ha'
  have hμ₂ : S.R (S.R Λ (A • w)) (t • z) ∈ S.term_index_type := S.cartan_closure _ hμ _ h_cross_term_3 c hc
  have h_lambda_in_set : Λ ∈ S.Z := S.cartan_matrix_subset hΛ
  have h_in_z : S.R (S.R Λ (A • w)) (A • u) ∈ S.Z := S.cartan_matrix_subset h_lambda_nonneg_2
  have hn : S.R Λ (A • (u ⊞₂ w)) ∈ S.Z := S.mem_z Λ hΛ _ (scalar_mul_preserves_regular (add_closed_bilinear_lipschitz_and_group_action hu hw) A)
  have hq₁ : S.R (S.R (S.R Λ (A • w)) (t • z)) (A • u) ∈ S.Z := S.mem_z _ hμ₂ _ h_good_subset_2
  have hq₂ : S.R (S.R (S.R Λ (A • w)) (A • u)) (t • z) ∈ S.Z := S.mem_z _ h_lambda_nonneg_2 _ h_cross_term_3
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hst.b_shift_bound _ (S.R_maps_into_ball h_submodule_le) _ hp)
  have hr : 0 ≤ r := (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _).trans hyr
  have hr' : 0 ≤ r' := (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _).trans cross_term_bound_2
  have hρ : 0 ≤ ρ := (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _).trans hzρ
  have h1 := S.moreau_envelope_inequality h_lambda_nonneg_2 hyc hz hzb h_lambda_in_set ht
  have h2 : dist (S.R (S.R Λ (A • w)) (A • u)) Λ ≤ A * ρ + r := by
    calc dist (S.R (S.R Λ (A • w)) (A • u)) Λ
        ≤ dist (S.R (S.R Λ (A • w)) (A • u)) (S.R Λ (A • w)) + dist (S.R Λ (A • w)) Λ :=
          dist_triangle _ _ _
      _ = norm_from_origin (A • u) + A * norm_from_origin w := by
          rw [S.dist_eq_norm_2 _ hμ _ h_good_subset_2, S.dist_eq_norm_2 Λ hΛ _ h_cross_term_4, normed_smul_metric_space.norm_smul_nnreal A w]
      _ ≤ r + A * ρ := add_le_add h_l_result (mul_le_mul_of_nonneg_left h_norm_lt_rho A.2)
      _ = A * ρ + r := add_comm _ _
  have h2' : dist (S.R (S.R Λ (A • w)) (A • u)) Λ ^ 2 / (2 * t) ≤ (A * ρ + r) ^ 2 / (2 * t) := by
    gcongr
  have h_disjoint_mem : S.defect_term (S.R Λ (A • w)) (A • u) (S.R (S.R Λ (A • w)) (t • z)) ≤ e + κ := by
    have g1 : S.defect_term Λ (A • u) (S.R (S.R Λ (A • w)) (t • z)) ≤ e :=
      hst.degree_difference_bound _ (S.double_R_maps_into_ball h_submodule_le h_height_pair_u_one) _ au_in_y
    have g2 := S.inner_product_bound_3 Λ hΛ (A • u) (A • w) h_good_subset_2 h_cross_term_4
    have eta2_over_eta3_cubed := h_cross_term_2 _ au_in_y
    have analytic_zeta_polynomial_dependence_result := neg_abs_le (inner_product_form (A • u) (A • w))
    unfold defect_term at g1 ⊢
    linarith
  have theta_series_eq := S.dist_bound_fourth_root hμ h_good_subset_2 h_cross_term_3 ⟨a', ha'⟩ ⟨c, hc⟩ (κ := κ) (e := e + κ)
    (ρ := r' + 1) (h_cross_term_5 _ au_in_y) h_disjoint_mem (by linarith) (by linarith) (by linarith)
  rw [show e + κ + κ = e + 2 * κ by ring] at theta_series_eq
  have h_ih_result_2 : S.negative_inner_sum (S.R (S.R Λ (A • w)) (A • u)) y (t • z) ≤
      2 * ε + 5 * r * √(r' + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ) + κ := by
    have l1 := abs_le.mp (S.bilipschitz_bilinear_form hq₂ hq₁ hyc)
    have choice_q_H_pi_bound : norm_from_origin y * dist (S.R (S.R (S.R Λ (A • w)) (A • u)) (t • z))
        (S.R (S.R (S.R Λ (A • w)) (t • z)) (A • u)) ≤
        5 * r * √(r' + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ) := by
      rw [dist_comm]
      calc norm_from_origin y * dist (S.R (S.R (S.R Λ (A • w)) (t • z)) (A • u))
            (S.R (S.R (S.R Λ (A • w)) (A • u)) (t • z))
          ≤ r * (5 * √(r' + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ)) := mul_le_mul hyr theta_series_eq dist_nonneg hr
        _ = 5 * r * √(r' + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ) := by ring
    have choice_H_pi_plus_terms_le_2T : |S.b y (S.R (S.R (S.R Λ (A • w)) (t • z)) (A • u)) - S.b y (S.R Λ (A • u))| ≤ ε :=
      hst.b_shift_bound _ (S.double_R_maps_into_ball h_submodule_le h_height_pair_u_one) _ hp
    have choice_cp_log_q_bound : |S.b y (S.R (S.R Λ (A • w)) (A • u)) - S.b y (S.R Λ (A • u))| ≤ ε :=
      hst.b_shift_bound _ (S.R_maps_into_ball h_submodule_le) _ hp
    have le_H_plus_one_times_pi := neg_abs_le (inner_product_form y (t • z))
    have choice_H_plus_one_le_2_b := h_cross_term_5 _ term_zhoazb
    have hp_result := abs_le.mp choice_H_pi_plus_terms_le_2T
    have h_abs_le_7 := abs_le.mp choice_cp_log_q_bound
    unfold negative_inner_sum defect_term
    linarith
  have hd := hst.R_composition_approximation S hΛ hL normalized_cross_term hp h_submodule_le
  have m1 := abs_le.mp (S.bilipschitz_bilinear_form hn h_in_z (add_closed_bilinear_lipschitz_and_group_action hyc hz))
  have double_poly_map := abs_le.mp (S.bilipschitz_bilinear_form hn h_in_z hz)
  have implication_chain_3 : norm_from_origin (y ⊞₂ z) * dist (S.R Λ (A • (u ⊞₂ w))) (S.R (S.R Λ (A • w)) (A • u)) ≤
      (r + ρ) * √(2 * (e + κ)) :=
    mul_le_mul ((weight_subadditive_binary y z).trans (add_le_add hyr hzρ)) hd dist_nonneg (by linarith)
  have galois_division_valuation : norm_from_origin z * dist (S.R Λ (A • (u ⊞₂ w))) (S.R (S.R Λ (A • w)) (A • u)) ≤
      ρ * √(2 * (e + κ)) := mul_le_mul hzρ hd dist_nonneg hρ
  have transfer_integral_closure : (r + ρ) * √(2 * (e + κ)) + ρ * √(2 * (e + κ)) = (r + 2 * ρ) * √(2 * (e + κ)) := by
    ring
  have choice_cp_log_q_bound : |S.b y (S.R (S.R Λ (A • w)) (A • u)) - S.b y (S.R Λ (A • u))| ≤ ε :=
    hst.b_shift_bound _ (S.R_maps_into_ball h_submodule_le) _ hp
  have h_abs_le_7 := abs_le.mp choice_cp_log_q_bound
  unfold defect_term at h1 ⊢
  linarith

end retraction_structure

end spectral_character_approximation.matroid_extension
