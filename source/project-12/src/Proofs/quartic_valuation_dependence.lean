import Proofs.descent_frame_reduction

noncomputable section
namespace bounded_height_framework.valuation_derivation_core
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework

def quartic_resultant_poly {B : Type} [CommRing B] (al Q w u : B) : B :=
  Q ^ 4 + 4 * al * w * Q ^ 3 + (6 * al ^ 2 * w ^ 2 - 4 * u ^ 2) * Q ^ 2 + (4 * al ^ 3 * w ^ 3 - 8 * al * w * u ^ 2) * Q

theorem quartic_symmetry_identity {B : Type} [CommRing B] (x t z derivation_pair_in_closure total_scale al : B) (eq : x ^ 8 + 1 = t ^ 8 + z ^ 8) (h1 : derivation_pair_in_closure ^ 8 = -1)
    (h2 : total_scale ^ 8 = -1) (ha : al ^ 4 = 2) :
    quartic_resultant_poly al (x ^ 2 + (derivation_pair_in_closure * t) ^ 2 - al * (z * total_scale)) (z * total_scale) (x * (derivation_pair_in_closure * t)) =
      quartic_resultant_poly al (z ^ 2 + total_scale ^ 2 - al * (x * (derivation_pair_in_closure * t))) (x * (derivation_pair_in_closure * t)) (z * total_scale) := by
  unfold quartic_resultant_poly
  linear_combination eq + t ^ 8 * h1 - h2 - ((z * total_scale) ^ 4 - (x * (derivation_pair_in_closure * t)) ^ 4) * ha

theorem vanishing_implies_dependence_valuation_derivation_core {F : Type} [Field F] (a : Fin 4 → F) (h3 : a 3 = 1) (derivation_pair_in_closure total_scale al : F) (h1 : derivation_pair_in_closure ^ 8 = -1)
    (h2 : total_scale ^ 8 = -1) (ha : al ^ 4 = 2) (q_bracket_bound : a 0 ^ 2 + (derivation_pair_in_closure * a 1) ^ 2 - al * (a 2 * total_scale) = 0)
    (pm_identity : a 2 ^ 2 + total_scale ^ 2 - al * (a 0 * (derivation_pair_in_closure * a 1)) = 0) : eighth_power_decomposition (closure_set a) := by
  refine ⟨1, al, a 0, derivation_pair_in_closure * a 1, a 2, total_scale, ha, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [closure_set]
  · simp [closure_set, mul_pow, h1]
  · simp [closure_set]
  · simp [closure_set, h2, h3]
  · linear_combination q_bracket_bound
  · linear_combination pm_identity

section
variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [approximation_class_valuation_derivation_core K t]
local notation "A" => unit_ball_subring_valuation_derivation_core K t
local notation "T" => twentieth_root_of_J K t

theorem eighth_root_neg_one_valuation {z : A} (hz : z ^ 8 = -1) : cross_pair_norm z = 1 := by
  have := congrArg cross_pair_norm hz
  rw [norm_pow_valuation_derivation_core, norm_neg_eq_norm_valuation_derivation_core, norm_of_one] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg_valuation_derivation_core z) (by norm_num)).1 this

theorem al_valuation_bounds (C : descent_data_structure_valuation_derivation_core_2 K t) {al : A} (ha : al ^ 4 = 2) : cross_pair_norm al ^ 4 = 1 / 2 ∧ 0 < cross_pair_norm al ∧ 1 / 2 < cross_pair_norm al ^ 2 := by
  have main_theorem_chain_3_main_implication_chains : cross_pair_norm al ^ 4 = 1 / 2 := by rw [← norm_pow_valuation_derivation_core, ha, C.norm_of_two_eq_half]
  have s0 : 0 < cross_pair_norm al := by
    rcases (norm_nonneg_valuation_derivation_core al).lt_or_eq with h | h
    · exact h
    · rw [← h] at main_theorem_chain_3_main_implication_chains; norm_num at main_theorem_chain_3_main_implication_chains
  have s1 := norm_le_one_valuation_derivation_core al
  refine ⟨main_theorem_chain_3_main_implication_chains, s0, ?_⟩
  by_contra h
  push_neg at h
  nlinarith [sq_nonneg (cross_pair_norm al), mul_nonneg (sq_nonneg (cross_pair_norm al)) (sub_nonneg.2 h)]

theorem rho_fixes_nearby_elements (C : descent_data_structure_valuation_derivation_core_2 K t) (hx : cross_pair_norm (C.x - T) < 1) (hz : cross_pair_norm (C.z - 1) < 1) (R : data_struct K t) (v : R.V) :
    R.ρ v C.x = R.T v ∧ R.ρ v C.z = 1 := by
  have a := R.z hx v
  have b := R.z hz v
  rw [map_sub] at a
  rw [map_sub, map_one] at b
  exact ⟨sub_eq_zero.1 a, sub_eq_zero.1 b⟩

theorem small_valuation_implies_zero_valuation_derivation_core (C : descent_data_structure_valuation_derivation_core_2 K t) {derivation_pair_in_closure total_scale al product_manifold_block_decomposition matrix_auxiliary_linear_relation_existence : A} (c1 : element_in_image_of_embedding derivation_pair_in_closure) (c2 : element_in_image_of_embedding total_scale) (mv_poly_add_coeff : element_in_image_of_embedding al)
    (h1 : derivation_pair_in_closure ^ 8 = -1) (h2 : total_scale ^ 8 = -1) (ha : al ^ 4 = 2) (hx : cross_pair_norm (C.x - T) < 1) (hz : cross_pair_norm (C.z - 1) < 1)
    (e1 : product_manifold_block_decomposition = C.x ^ 2 + (derivation_pair_in_closure * T) ^ 2 - al * (C.z * total_scale)) (e2 : matrix_auxiliary_linear_relation_existence = C.z ^ 2 + total_scale ^ 2 - al * (C.x * (derivation_pair_in_closure * T)))
    (g23_has_valuation_one : cross_pair_norm product_manifold_block_decomposition < cross_pair_norm (2 * al)) (product_le_exponential : cross_pair_norm matrix_auxiliary_linear_relation_existence < cross_pair_norm (2 * al)) : product_manifold_block_decomposition = 0 ∧ matrix_auxiliary_linear_relation_existence = 0 := by
  have nested_aeval_evaluation_map := C.nested_aeval_evaluation_map
  have degree_shifted_map := C.degree_shifted_map
  have g1 : mem_gauss_valuation_set 2 product_manifold_block_decomposition := by rw [e1]; gg
  have g2 : mem_gauss_valuation_set 2 matrix_auxiliary_linear_relation_existence := by rw [e2]; gg
  have e := quartic_symmetry_identity C.x T C.z derivation_pair_in_closure total_scale al C.eq h1 h2 ha
  rw [← e1, ← e2] at e
  obtain ⟨main_theorem_chain_3_main_implication_chains, s0, pfaffian_as_determinant_of_submatrix⟩ := al_valuation_bounds C ha
  have h_poincare : cross_pair_norm (2 * al) = cross_pair_norm al / 2 := by rw [(element_in_image_of_embedding.unit_of_nat 2).valuation_mul_nonneg, C.norm_of_two_eq_half]; ring
  by_contra kernel_nonzero_3
  obtain ⟨π, dynamical_system, hπ⟩ := exists_unit_with_max_valuation product_manifold_block_decomposition matrix_auxiliary_linear_relation_existence
  have hp : 0 < cross_pair_norm π := by
    rw [hπ]
    by_cases q_bracket_bound : product_manifold_block_decomposition = 0
    · exact (norm_pos_of_ne_zero_valuation_derivation_core fun pm_identity => kernel_nonzero_3 ⟨q_bracket_bound, pm_identity⟩).trans_le (le_max_right _ _)
    · exact (norm_pos_of_ne_zero_valuation_derivation_core q_bracket_bound).trans_le (le_max_left _ _)
  have pi_ne_zero_3 : π ≠ 0 := ne_zero_of_norm_pos hp
  have hm : cross_pair_norm π < cross_pair_norm al / 2 := by rw [hπ, ← h_poincare]; exact max_lt g23_has_valuation_one product_le_exponential
  obtain ⟨q_bracket_bound, aeval_valuation_one_preserved, -, h_div_bound_2⟩ := dynamical_system.factor_unit_valuation_le ((le_max_left _ _).trans_eq hπ.symm : cross_pair_norm product_manifold_block_decomposition ≤ cross_pair_norm π)
  obtain ⟨pm_identity, truncated_expansion, -, h_truncated_remainder⟩ := dynamical_system.factor_unit_valuation_le ((le_max_right _ _).trans_eq hπ.symm : cross_pair_norm matrix_auxiliary_linear_relation_existence ≤ cross_pair_norm π)
  have key : (2 ^ 2 * al ^ 3 * π) * ((C.z * total_scale) ^ 3 * q_bracket_bound - (C.x * (derivation_pair_in_closure * T)) ^ 3 * pm_identity) =
      -((2 ^ 3 * al * π) * ((C.x * (derivation_pair_in_closure * T)) * (C.z * total_scale) ^ 2 * pm_identity - (C.z * total_scale) * (C.x * (derivation_pair_in_closure * T)) ^ 2 * q_bracket_bound) +
        (2 * al ^ 2 * π ^ 2) * (3 * ((C.z * total_scale) ^ 2 * q_bracket_bound ^ 2 - (C.x * (derivation_pair_in_closure * T)) ^ 2 * pm_identity ^ 2)) +
        (2 ^ 2 * π ^ 2) * ((C.z * total_scale) ^ 2 * pm_identity ^ 2 - (C.x * (derivation_pair_in_closure * T)) ^ 2 * q_bracket_bound ^ 2) +
        (2 ^ 2 * al * π ^ 3) * ((C.z * total_scale) * q_bracket_bound ^ 3 - (C.x * (derivation_pair_in_closure * T)) * pm_identity ^ 3) +
        π ^ 4 * (q_bracket_bound ^ 4 - pm_identity ^ 4)) := by
    rw [aeval_valuation_one_preserved, truncated_expansion] at e
    unfold quartic_resultant_poly at e
    linear_combination e
  have h_c_sq_bound : element_in_image_of_embedding (2 ^ 2 * al ^ 3 * π) := (((element_in_image_of_embedding.unit_of_nat 2).pow 2).mul (mv_poly_add_coeff.pow 3)).mul dynamical_system
  have four_element_fin_vector : cross_pair_norm (2 ^ 2 * al ^ 3 * π) = cross_pair_norm al ^ 3 * cross_pair_norm π / 4 := by
    rw [(((element_in_image_of_embedding.unit_of_nat 2).pow 2).mul (mv_poly_add_coeff.pow 3)).valuation_mul_nonneg, ((element_in_image_of_embedding.unit_of_nat 2).pow 2).valuation_mul_nonneg, norm_pow_valuation_derivation_core, norm_pow_valuation_derivation_core, C.norm_of_two_eq_half]; ring
  have t1 : ∀ g, cross_pair_norm ((2 ^ 3 * al * π) * g) < cross_pair_norm al ^ 3 * cross_pair_norm π / 4 := fun g => by
    refine (valuation_mul_le_left _ _).trans_lt ?_
    rw [(((element_in_image_of_embedding.unit_of_nat 2).pow 3).mul mv_poly_add_coeff).valuation_mul_nonneg, ((element_in_image_of_embedding.unit_of_nat 2).pow 3).valuation_mul_nonneg, norm_pow_valuation_derivation_core, C.norm_of_two_eq_half]
    nlinarith [mul_pos (mul_pos s0 hp) (sub_pos.2 pfaffian_as_determinant_of_submatrix)]
  have t2 : ∀ g, cross_pair_norm ((2 * al ^ 2 * π ^ 2) * g) < cross_pair_norm al ^ 3 * cross_pair_norm π / 4 := fun g => by
    refine (valuation_mul_le_left _ _).trans_lt ?_
    rw [((element_in_image_of_embedding.unit_of_nat 2).mul (mv_poly_add_coeff.pow 2)).valuation_mul_nonneg, (element_in_image_of_embedding.unit_of_nat 2).valuation_mul_nonneg, norm_pow_valuation_derivation_core, norm_pow_valuation_derivation_core, C.norm_of_two_eq_half]
    nlinarith [mul_pos (mul_pos (pow_pos s0 2) hp) (by linarith : (0 : ℝ) < cross_pair_norm al - 2 * cross_pair_norm π)]
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : ∀ g, cross_pair_norm ((2 ^ 2 * π ^ 2) * g) < cross_pair_norm al ^ 3 * cross_pair_norm π / 4 := fun g => by
    refine (valuation_mul_le_left _ _).trans_lt ?_
    rw [((element_in_image_of_embedding.unit_of_nat 2).pow 2).valuation_mul_nonneg, norm_pow_valuation_derivation_core, norm_pow_valuation_derivation_core, C.norm_of_two_eq_half]
    have : cross_pair_norm π < cross_pair_norm al ^ 3 := by nlinarith [mul_pos s0 (sub_pos.2 pfaffian_as_determinant_of_submatrix)]
    nlinarith [mul_pos hp (sub_pos.2 this)]
  have norm_of_four_lt_t : ∀ g, cross_pair_norm ((2 ^ 2 * al * π ^ 3) * g) < cross_pair_norm al ^ 3 * cross_pair_norm π / 4 := fun g => by
    refine (valuation_mul_le_left _ _).trans_lt ?_
    rw [(((element_in_image_of_embedding.unit_of_nat 2).pow 2).mul mv_poly_add_coeff).valuation_mul_nonneg, ((element_in_image_of_embedding.unit_of_nat 2).pow 2).valuation_mul_nonneg, norm_pow_valuation_derivation_core, norm_pow_valuation_derivation_core, C.norm_of_two_eq_half]
    nlinarith [mul_pos (mul_pos s0 hp) (mul_pos (by linarith : (0 : ℝ) < cross_pair_norm al - cross_pair_norm π)
      (by linarith : (0 : ℝ) < cross_pair_norm al + cross_pair_norm π))]
  have height_decrease_and_nor_bound_conclusion : ∀ g, cross_pair_norm (π ^ 4 * g) < cross_pair_norm al ^ 3 * cross_pair_norm π / 4 := fun g => by
    refine (valuation_mul_le_left _ _).trans_lt ?_
    rw [norm_pow_valuation_derivation_core]
    have hd : (0 : ℝ) < cross_pair_norm al / 2 - cross_pair_norm π := by linarith
    nlinarith [pow_pos hp 4, mul_pos (pow_pos hp 3) hd, mul_pos (pow_pos hp 2) (pow_pos hd 2), mul_pos hp (pow_pos hd 3)]
  have hw : cross_pair_norm ((C.z * total_scale) ^ 3 * q_bracket_bound - (C.x * (derivation_pair_in_closure * T)) ^ 3 * pm_identity) < 1 := by
    refine h_c_sq_bound.valuation_lt_of_unit_mul ?_
    rw [key, norm_neg_eq_norm_valuation_derivation_core, four_element_fin_vector]
    exact valuation_add_lt_max (valuation_add_lt_max (valuation_add_lt_max (valuation_add_lt_max (t1 _) (t2 _)) (bound_on_bind_one_pow_lie_lattice_entry_bounds _)) (norm_of_four_lt_t _)) (height_decrease_and_nor_bound_conclusion _)
  obtain ⟨R, -, -, r1, r2⟩ := C.red [(2, q_bracket_bound), (2, pm_identity)] ⟨h_div_bound_2 2 g1, h_truncated_remainder 2 g2⟩
  have int_matrix_to_rat_bilinear_form_shift_operator : ∀ v, R.ρ v q_bracket_bound = 0 ∧ R.ρ v pm_identity = 0 := fun v => by
    have e0 := R.z hw v
    obtain ⟨ex, int_mv_polynomial_eval⟩ := rho_fixes_nearby_elements C hx hz R v
    simp only [map_sub, map_mul, map_pow, ex, int_mv_polynomial_eval, one_mul] at e0
    have n1 : R.ρ v derivation_pair_in_closure ≠ 0 := R.nz c1 (eighth_root_neg_one_valuation h1) v
    have norm_of_two_eq_half : R.ρ v total_scale ≠ 0 := R.nz c2 (eighth_root_neg_one_valuation h2) v
    have drop_first_var_aeval := valuation_structure_valuation_derivation_core.zero_2 (y := R.ρ v total_scale ^ 3 * R.ρ v q_bracket_bound) (x := R.ρ v derivation_pair_in_closure ^ 3 * R.ρ v pm_identity) (R.theta_diff_in_valuation_subring v) (valuation_structure_valuation_derivation_core.Top_t_pow_t 6)
      ((valuation_structure_valuation_derivation_core.H.case_analysis_map (pow_mem (data_struct.case_analysis_map (R := R) c1 v) 3)).mul (r2.1 v))
      ((valuation_structure_valuation_derivation_core.H.case_analysis_map (pow_mem (data_struct.case_analysis_map (R := R) c2 v) 3)).mul (r1.1 v)) (by linear_combination e0) (by norm_num)
    have product_le_c_m_sq_one_le_cm : R.ρ v pm_identity = 0 := (mul_eq_zero.1 drop_first_var_aeval).resolve_left (pow_ne_zero 3 n1)
    rw [product_le_c_m_sq_one_le_cm, mul_zero, sub_zero] at e0
    exact ⟨(mul_eq_zero.1 e0).resolve_left (pow_ne_zero 3 norm_of_two_eq_half), product_le_c_m_sq_one_le_cm⟩
  have l1 : cross_pair_norm product_manifold_block_decomposition < cross_pair_norm π := by rw [aeval_valuation_one_preserved]; exact dynamical_system.lower_tail_sup pi_ne_zero_3 ((R.ker q_bracket_bound).2 fun v => (int_matrix_to_rat_bilinear_form_shift_operator v).1)
  have height_2_decomposition : cross_pair_norm matrix_auxiliary_linear_relation_existence < cross_pair_norm π := by rw [truncated_expansion]; exact dynamical_system.lower_tail_sup pi_ne_zero_3 ((R.ker pm_identity).2 fun v => (int_matrix_to_rat_bilinear_form_shift_operator v).2)
  have := max_lt l1 height_2_decomposition
  rw [← hπ] at this
  exact lt_irrefl _ this

theorem product_valuation_one (C : descent_data_structure_valuation_derivation_core_2 K t) {derivation_pair_in_closure total_scale : A} (c1 : element_in_image_of_embedding derivation_pair_in_closure) (c2 : element_in_image_of_embedding total_scale) (h1 : derivation_pair_in_closure ^ 8 = -1) (h2 : total_scale ^ 8 = -1)
    (hx : cross_pair_norm (C.x - T) < 1) (hz : cross_pair_norm (C.z - 1) < 1) :
    cross_pair_norm (C.z * total_scale) = 1 ∧ cross_pair_norm (C.x * (derivation_pair_in_closure * T)) = 1 := by
  constructor
  · have := C.unit_mul_preserves_order (u := C.z * total_scale) (g := 1) fun R v => by
      rw [map_mul, (rho_fixes_nearby_elements C hx hz R v).2, one_mul]; exact R.nz c2 (eighth_root_neg_one_valuation h2) v
    simpa [norm_of_one] using this
  · have := C.unit_mul_preserves_order (u := C.x * (derivation_pair_in_closure * T)) (g := 1) fun R v => by
      rw [map_mul, map_mul, (rho_fixes_nearby_elements C hx hz R v).1]
      exact mul_ne_zero (valuation_structure_valuation_derivation_core.t_ne_zero_lemma (R.theta_diff_in_valuation_subring v)) (mul_ne_zero (R.nz c1 (eighth_root_neg_one_valuation h1) v) (valuation_structure_valuation_derivation_core.t_ne_zero_lemma (R.theta_diff_in_valuation_subring v)))
    simpa [norm_of_one] using this

theorem division_approximation_in_valuation_ring {π Q e w : A} (dynamical_system : element_in_image_of_embedding π) (ce : element_in_image_of_embedding e) (hw : cross_pair_norm w = 1) (hQ : cross_pair_norm Q ≤ cross_pair_norm π)
    (h : cross_pair_norm (Q - e * w) < cross_pair_norm π) : ∃ q f, Q = π * q ∧ e = π * f ∧ element_in_image_of_embedding f ∧ cross_pair_norm (q - f * w) < 1 := by
  have he : cross_pair_norm e ≤ cross_pair_norm π := by
    have : cross_pair_norm (e * w) ≤ cross_pair_norm π := by
      have := valuation_sub_le_max_valuation_derivation_core hQ h.le
      rwa [sub_sub_cancel] at this
    rwa [ce.valuation_mul_nonneg, hw, mul_one] at this
  obtain ⟨f, rfl, cf, -⟩ := dynamical_system.factor_unit_valuation_le he
  obtain ⟨q, rfl, -, -⟩ := dynamical_system.factor_unit_valuation_le hQ
  refine ⟨q, f, rfl, rfl, cf ce, dynamical_system.valuation_lt_of_unit_mul ?_⟩
  rw [show π * (q - f * w) = π * q - π * f * w by ring]
  exact h

theorem real_inequality_chain_for_s_m {s m : ℝ} (s0 : 0 < s) (pfaffian_as_determinant_of_submatrix : 1 / 2 < s ^ 2) (main_theorem_chain_3_main_implication_chains : s ^ 4 = 1 / 2) (hp : s / 2 < m)
    (aeval_homogeneous_scaling_span_integrality_transcendence : 2 * s * m < 1) (m1 : m ≤ 1) :
    (1 / 2) ^ 2 * s ^ 3 * m < s ^ 2 * m ^ 2 / 2 ∧ (1 / 2) ^ 3 * s * m < s ^ 2 * m ^ 2 / 2 ∧
      (1 / 2) ^ 2 * m ^ 2 < s ^ 2 * m ^ 2 / 2 ∧ (1 / 2) ^ 2 * s * m ^ 3 < s ^ 2 * m ^ 2 / 2 ∧
      m ^ 4 < s ^ 2 * m ^ 2 / 2 := by
  have hp0 : 0 < m := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · nlinarith [mul_pos (mul_pos (pow_pos s0 2) hp0) (by linarith : (0 : ℝ) < 2 * m - s)]
  · have : 0 < 4 * s * m - 1 := by nlinarith [mul_pos s0 (by linarith : (0 : ℝ) < m - s / 2)]
    nlinarith [mul_pos (mul_pos s0 hp0) this]
  · nlinarith [mul_pos (pow_pos hp0 2) (sub_pos.2 pfaffian_as_determinant_of_submatrix)]
  · have s1 : s ≤ 1 := by nlinarith
    have : 0 < 2 * s - m := by nlinarith
    nlinarith [mul_pos (mul_pos s0 (pow_pos hp0 2)) this]
  · have module_hom : 2 * m ^ 2 < s ^ 2 := by
      nlinarith [mul_pos (pow_pos s0 2) (pow_pos hp0 2), mul_pos (mul_pos s0 hp0) (by linarith : (0 : ℝ) < 1 - 2 * s * m)]
    nlinarith [mul_pos (pow_pos hp0 2) (by linarith : (0 : ℝ) < s ^ 2 - 2 * m ^ 2)]

theorem existence_of_eighth_root_solution (C : descent_data_structure_valuation_derivation_core_2 K t) {derivation_pair_in_closure total_scale al e1 e2 : A} (c1 : element_in_image_of_embedding derivation_pair_in_closure) (c2 : element_in_image_of_embedding total_scale) (mv_poly_add_coeff : element_in_image_of_embedding al) (e1_homogeneous : element_in_image_of_embedding e1)
    (h_homogeneous_2 : element_in_image_of_embedding e2) (h1 : derivation_pair_in_closure ^ 8 = -1) (h2 : total_scale ^ 8 = -1) (ha : al ^ 4 = 2) (hx : cross_pair_norm (C.x - T) < 1)
    (hz : cross_pair_norm (C.z - 1) < 1) (g23_has_valuation_one : cross_pair_norm (al * e1) < cross_pair_norm (2 : A)) (product_le_exponential : cross_pair_norm (al * e2) < cross_pair_norm (2 : A))
    (r1 : cross_pair_norm (C.x ^ 2 + (derivation_pair_in_closure * T) ^ 2 - al * (C.z * total_scale) - e1 * (C.z * total_scale)) < cross_pair_norm (2 * al))
    (r2 : cross_pair_norm (C.z ^ 2 + total_scale ^ 2 - al * (C.x * (derivation_pair_in_closure * T)) - e2 * (C.x * (derivation_pair_in_closure * T))) < cross_pair_norm (2 * al)) :
    ∃ period_matrix_col0 between_points_inequality : A, element_in_image_of_embedding period_matrix_col0 ∧ element_in_image_of_embedding between_points_inequality ∧ period_matrix_col0 ^ 8 = -1 ∧ between_points_inequality ^ 8 = -1 ∧ C.x ^ 2 + (period_matrix_col0 * T) ^ 2 - al * (C.z * between_points_inequality) = 0 ∧
      C.z ^ 2 + between_points_inequality ^ 2 - al * (C.x * (period_matrix_col0 * T)) = 0 := by
  have nested_aeval_evaluation_map := C.nested_aeval_evaluation_map
  have degree_shifted_map := C.degree_shifted_map
  obtain ⟨main_theorem_chain_3_main_implication_chains, s0, pfaffian_as_determinant_of_submatrix⟩ := al_valuation_bounds C ha
  have h_poincare : cross_pair_norm (2 * al) = cross_pair_norm al / 2 := by rw [(element_in_image_of_embedding.unit_of_nat 2).valuation_mul_nonneg, C.norm_of_two_eq_half]; ring
  have dynamical_height : element_in_image_of_embedding (2 * al) := (element_in_image_of_embedding.unit_of_nat 2).mul mv_poly_add_coeff
  have s1 : cross_pair_norm al < 1 := by nlinarith [norm_le_one_valuation_derivation_core al]
  obtain ⟨h_w_le_n, base_u_squared⟩ := product_valuation_one C c1 c2 h1 h2 hx hz
  set product_manifold_block_decomposition := C.x ^ 2 + (derivation_pair_in_closure * T) ^ 2 - al * (C.z * total_scale) with product_block_def
  set matrix_auxiliary_linear_relation_existence := C.z ^ 2 + total_scale ^ 2 - al * (C.x * (derivation_pair_in_closure * T)) with aux_linear_relation
  have g1 : mem_gauss_valuation_set 2 product_manifold_block_decomposition := by rw [product_block_def]; gg
  have g2 : mem_gauss_valuation_set 2 matrix_auxiliary_linear_relation_existence := by rw [aux_linear_relation]; gg
  have e := quartic_symmetry_identity C.x T C.z derivation_pair_in_closure total_scale al C.eq h1 h2 ha
  rw [← product_block_def, ← aux_linear_relation] at e
  have log_deriv_quotient_bound : cross_pair_norm e1 < 1 / (2 * cross_pair_norm al) := by
    rw [mv_poly_add_coeff.valuation_mul_nonneg, C.norm_of_two_eq_half] at g23_has_valuation_one; rw [lt_div_iff₀ (by positivity)]; linarith
  have h_log_deriv_bound : cross_pair_norm e2 < 1 / (2 * cross_pair_norm al) := by
    rw [mv_poly_add_coeff.valuation_mul_nonneg, C.norm_of_two_eq_half] at product_le_exponential; rw [lt_div_iff₀ (by positivity)]; linarith
  have integral_valued_implies_bounded_denominator : cross_pair_norm product_manifold_block_decomposition < 1 / (2 * cross_pair_norm al) := by
    have : cross_pair_norm (e1 * (C.z * total_scale)) < 1 / (2 * cross_pair_norm al) := by rw [e1_homogeneous.valuation_mul_nonneg, h_w_le_n, mul_one]; exact log_deriv_quotient_bound
    have hh := valuation_add_lt_max (r1.trans_le (by rw [h_poincare]; rw [le_div_iff₀ (by positivity)]; nlinarith)) this
    rwa [sub_add_cancel] at hh
  have norm_inv_two_rat_le_one : cross_pair_norm matrix_auxiliary_linear_relation_existence < 1 / (2 * cross_pair_norm al) := by
    have : cross_pair_norm (e2 * (C.x * (derivation_pair_in_closure * T))) < 1 / (2 * cross_pair_norm al) := by rw [h_homogeneous_2.valuation_mul_nonneg, base_u_squared, mul_one]; exact h_log_deriv_bound
    have hh := valuation_add_lt_max (r2.trans_le (by rw [h_poincare]; rw [le_div_iff₀ (by positivity)]; nlinarith)) this
    rwa [sub_add_cancel] at hh
  rcases lt_trichotomy (max (cross_pair_norm product_manifold_block_decomposition) (cross_pair_norm matrix_auxiliary_linear_relation_existence)) (cross_pair_norm (2 * al)) with hM | hM | hM
  · obtain ⟨a1, a2⟩ := small_valuation_implies_zero_valuation_derivation_core C c1 c2 mv_poly_add_coeff h1 h2 ha hx hz product_block_def aux_linear_relation ((le_max_left _ _).trans_lt hM)
      ((le_max_right _ _).trans_lt hM)
    exact ⟨derivation_pair_in_closure, total_scale, c1, c2, h1, h2, a1, a2⟩
  ·
    obtain ⟨q_bracket_bound, f1, aeval_valuation_one_preserved, -, h_approx_bound, d1⟩ := division_approximation_in_valuation_ring dynamical_height e1_homogeneous h_w_le_n ((le_max_left _ _).trans_eq hM) r1
    obtain ⟨pm_identity, f2, truncated_expansion, -, h_remainder_bound_2, d2⟩ := division_approximation_in_valuation_ring dynamical_height h_homogeneous_2 base_u_squared ((le_max_right _ _).trans_eq hM) r2
    have key : (2 : A) ^ 4 * (((C.z * total_scale) ^ 2 * q_bracket_bound * (C.z * total_scale + q_bracket_bound) - (C.x * (derivation_pair_in_closure * T)) ^ 2 * pm_identity * (C.x * (derivation_pair_in_closure * T) + pm_identity)) +
        (2 * (q_bracket_bound ^ 4 - pm_identity ^ 4) + 2 ^ 2 * ((C.z * total_scale) * q_bracket_bound ^ 3 - (C.x * (derivation_pair_in_closure * T)) * pm_identity ^ 3) +
          2 * ((C.z * total_scale) ^ 2 * q_bracket_bound ^ 2 - (C.x * (derivation_pair_in_closure * T)) ^ 2 * pm_identity ^ 2) -
          al ^ 2 * ((C.x * (derivation_pair_in_closure * T)) ^ 2 * q_bracket_bound ^ 2 - (C.z * total_scale) ^ 2 * pm_identity ^ 2) -
          al ^ 2 * ((C.z * total_scale) * (C.x * (derivation_pair_in_closure * T)) ^ 2 * q_bracket_bound - (C.x * (derivation_pair_in_closure * T)) * (C.z * total_scale) ^ 2 * pm_identity))) = 0 := by
      rw [aeval_valuation_one_preserved, truncated_expansion] at e
      unfold quartic_resultant_poly at e
      linear_combination e - (16 * (q_bracket_bound ^ 4 - pm_identity ^ 4) + 32 * ((C.z * total_scale) * q_bracket_bound ^ 3 - (C.x * (derivation_pair_in_closure * T)) * pm_identity ^ 3) +
        24 * ((C.z * total_scale) ^ 2 * q_bracket_bound ^ 2 - (C.x * (derivation_pair_in_closure * T)) ^ 2 * pm_identity ^ 2) +
        8 * ((C.z * total_scale) ^ 3 * q_bracket_bound - (C.x * (derivation_pair_in_closure * T)) ^ 3 * pm_identity)) * ha
    have F_a_relation := (mul_eq_zero.1 key).resolve_left (pow_ne_zero 4 C.two_nonzero)
    have char_coeff_map_range : ∀ g : A, cross_pair_norm (2 * g) < 1 := fun g => (valuation_mul_le_left _ _).trans_lt (by rw [C.norm_of_two_eq_half]; norm_num)
    have main_result_25 : ∀ g : A, cross_pair_norm (2 ^ 2 * g) < 1 := fun g => (valuation_mul_le_left _ _).trans_lt (by rw [norm_pow_valuation_derivation_core, C.norm_of_two_eq_half]; norm_num)
    have admissible_valuation_lt : ∀ g : A, cross_pair_norm (al ^ 2 * g) < 1 := fun g => (valuation_mul_le_left _ _).trans_lt (by
      rw [norm_pow_valuation_derivation_core]; nlinarith [norm_nonneg_valuation_derivation_core al])
    have hw : cross_pair_norm ((C.z * total_scale) ^ 2 * q_bracket_bound * (C.z * total_scale + q_bracket_bound) - (C.x * (derivation_pair_in_closure * T)) ^ 2 * pm_identity * (C.x * (derivation_pair_in_closure * T) + pm_identity)) < 1 := by
      rw [eq_neg_of_add_eq_zero_left F_a_relation, norm_neg_eq_norm_valuation_derivation_core]
      exact valuation_sub_lt_max (valuation_sub_lt_max (valuation_add_lt_max (valuation_add_lt_max (char_coeff_map_range _) (main_result_25 _)) (char_coeff_map_range _)) (admissible_valuation_lt _)) (admissible_valuation_lt _)
    obtain ⟨R, -⟩ := C.red [] trivial
    have v := R.root
    have e0 := R.z hw v
    have h_finrank_sum_eq := R.z d1 v
    have finrank_dual_sum := R.z d2 v
    obtain ⟨ex, int_mv_polynomial_eval⟩ := rho_fixes_nearby_elements C hx hz R v
    simp only [map_sub, map_mul, map_add, map_pow, ex, int_mv_polynomial_eval, one_mul] at e0 h_finrank_sum_eq finrank_dual_sum
    rw [sub_eq_zero.1 h_finrank_sum_eq, sub_eq_zero.1 finrank_dual_sum] at e0
    have n1 : R.ρ v derivation_pair_in_closure ≠ 0 := R.nz c1 (eighth_root_neg_one_valuation h1) v
    have norm_of_two_eq_half : R.ρ v total_scale ≠ 0 := R.nz c2 (eighth_root_neg_one_valuation h2) v
    have drop_first_var_aeval := valuation_structure_valuation_derivation_core.zero_2 (y := R.ρ v total_scale ^ 4 * (R.ρ v f1 * (1 + R.ρ v f1)))
      (x := R.ρ v derivation_pair_in_closure ^ 4 * (R.ρ v f2 * (1 + R.ρ v f2))) (R.theta_diff_in_valuation_subring v) (valuation_structure_valuation_derivation_core.Top_t_pow_t 8)
      (valuation_structure_valuation_derivation_core.H.case_analysis_map (mul_mem (pow_mem (data_struct.case_analysis_map (R := R) c1 v) 4) (mul_mem (data_struct.case_analysis_map (R := R) h_remainder_bound_2 v)
        (add_mem (one_mem _) (data_struct.case_analysis_map (R := R) h_remainder_bound_2 v)))))
      (valuation_structure_valuation_derivation_core.H.case_analysis_map (mul_mem (pow_mem (data_struct.case_analysis_map (R := R) c2 v) 4) (mul_mem (data_struct.case_analysis_map (R := R) h_approx_bound v)
        (add_mem (one_mem _) (data_struct.case_analysis_map (R := R) h_approx_bound v))))) (by linear_combination e0) (by norm_num)
    have product_le_c_m_sq_one_le_cm := (mul_eq_zero.1 drop_first_var_aeval).resolve_left (pow_ne_zero 4 n1)
    have product_le_c_m_sq_both_le_m : R.ρ v total_scale ^ 4 * (R.ρ v f1 * (1 + R.ρ v f1)) = 0 := by
      linear_combination e0 + (R.T v) ^ 8 * R.ρ v derivation_pair_in_closure ^ 4 * product_le_c_m_sq_one_le_cm
    have k1' := (mul_eq_zero.1 product_le_c_m_sq_both_le_m).resolve_left (pow_ne_zero 4 norm_of_two_eq_half)
    have ch : ∀ f q w : A, element_in_image_of_embedding f → cross_pair_norm (q - f * w) < 1 → R.ρ v f * (1 + R.ρ v f) = 0 →
        cross_pair_norm q < 1 ∨ cross_pair_norm (q + w) < 1 := fun f q w cf d k => by
      rcases mul_eq_zero.1 k with k | k
      · left
        have approx_construction : cross_pair_norm f < 1 := R.scale_selection_lt_one f cf v k
        have := valuation_add_lt_max d ((valuation_mul_le_left f w).trans_lt approx_construction)
        rwa [sub_add_cancel] at this
      · right
        have approx_construction : cross_pair_norm (1 + f) < 1 := R.scale_selection_lt_one (1 + f) (element_in_image_of_embedding.one_2.add cf) v (by rw [map_add, map_one]; exact k)
        have := valuation_add_lt_max d ((valuation_mul_le_left (1 + f) w).trans_lt approx_construction)
        rwa [show q - f * w + (1 + f) * w = q + w by ring] at this
    have neg_pow_eight : ∀ {z : A}, z ^ 8 = -1 → (-z) ^ 8 = -1 := fun h => by rw [neg_pow, h]; norm_num
    obtain ⟨between_points_inequality, parameter_method_second_application, exists_lift_with_decomposition, bound_a_pow_c, b_ge_one⟩ : ∃ between_points_inequality : A, element_in_image_of_embedding between_points_inequality ∧ between_points_inequality ^ 8 = -1 ∧ between_points_inequality ^ 2 = total_scale ^ 2 ∧
        cross_pair_norm (C.x ^ 2 + (derivation_pair_in_closure * T) ^ 2 - al * (C.z * between_points_inequality)) < cross_pair_norm (2 * al) := by
      rcases ch _ _ _ h_approx_bound d1 k1' with h | h
      · exact ⟨total_scale, c2, h2, rfl, by rw [← product_block_def, aeval_valuation_one_preserved]; exact dynamical_height.lower_tail_sup (ne_zero_of_norm_pos (by rw [h_poincare]; linarith)) h⟩
      · refine ⟨-total_scale, c2.val_le_neg, neg_pow_eight h2, neg_sq total_scale, ?_⟩
        rw [show C.x ^ 2 + (derivation_pair_in_closure * T) ^ 2 - al * (C.z * -total_scale) = product_manifold_block_decomposition + 2 * al * (C.z * total_scale) by rw [product_block_def]; ring, aeval_valuation_one_preserved,
          show 2 * al * q_bracket_bound + 2 * al * (C.z * total_scale) = 2 * al * (q_bracket_bound + C.z * total_scale) by ring]
        exact dynamical_height.lower_tail_sup (ne_zero_of_norm_pos (by rw [h_poincare]; linarith)) h
    obtain ⟨period_matrix_col0, parameter_method_main_application, hw1, card_product_le_bound, padic_valuation_prop⟩ : ∃ period_matrix_col0 : A, element_in_image_of_embedding period_matrix_col0 ∧ period_matrix_col0 ^ 8 = -1 ∧ period_matrix_col0 ^ 2 = derivation_pair_in_closure ^ 2 ∧
        cross_pair_norm (C.z ^ 2 + total_scale ^ 2 - al * (C.x * (period_matrix_col0 * T))) < cross_pair_norm (2 * al) := by
      rcases ch _ _ _ h_remainder_bound_2 d2 product_le_c_m_sq_one_le_cm with h | h
      · exact ⟨derivation_pair_in_closure, c1, h1, rfl, by rw [← aux_linear_relation, truncated_expansion]; exact dynamical_height.lower_tail_sup (ne_zero_of_norm_pos (by rw [h_poincare]; linarith)) h⟩
      · refine ⟨-derivation_pair_in_closure, c1.val_le_neg, neg_pow_eight h1, neg_sq derivation_pair_in_closure, ?_⟩
        rw [show C.z ^ 2 + total_scale ^ 2 - al * (C.x * (-derivation_pair_in_closure * T)) = matrix_auxiliary_linear_relation_existence + 2 * al * (C.x * (derivation_pair_in_closure * T)) by rw [aux_linear_relation]; ring, truncated_expansion,
          show 2 * al * pm_identity + 2 * al * (C.x * (derivation_pair_in_closure * T)) = 2 * al * (pm_identity + C.x * (derivation_pair_in_closure * T)) by ring]
        exact dynamical_height.lower_tail_sup (ne_zero_of_norm_pos (by rw [h_poincare]; linarith)) h
    have s1' : (period_matrix_col0 * T) ^ 2 = (derivation_pair_in_closure * T) ^ 2 := by rw [mul_pow, mul_pow, card_product_le_bound]
    obtain ⟨a1, a2⟩ := small_valuation_implies_zero_valuation_derivation_core C parameter_method_main_application parameter_method_second_application mv_poly_add_coeff hw1 exists_lift_with_decomposition ha hx hz rfl rfl (by rw [s1']; exact b_ge_one)
      (by rw [bound_a_pow_c]; exact padic_valuation_prop)
    exact ⟨period_matrix_col0, between_points_inequality, parameter_method_main_application, parameter_method_second_application, hw1, exists_lift_with_decomposition, a1, a2⟩
  ·
    exfalso
    obtain ⟨π, dynamical_system, hπ⟩ := exists_unit_with_max_valuation product_manifold_block_decomposition matrix_auxiliary_linear_relation_existence
    have hp : cross_pair_norm (2 * al) < cross_pair_norm π := hπ ▸ hM
    have hp0 : 0 < cross_pair_norm π := (norm_nonneg_valuation_derivation_core _).trans_lt hp
    have pi_ne_zero_3 : π ≠ 0 := ne_zero_of_norm_pos hp0
    have hm1 : cross_pair_norm π < 1 / (2 * cross_pair_norm al) := by rw [hπ]; exact max_lt integral_valued_implies_bounded_denominator norm_inv_two_rat_le_one
    rw [h_poincare] at hp
    have aeval_homogeneous_scaling_span_integrality_transcendence : 2 * cross_pair_norm al * cross_pair_norm π < 1 := by rwa [lt_div_iff₀ (by positivity), mul_comm] at hm1
    obtain ⟨q_bracket_bound, f1, aeval_valuation_one_preserved, -, h_approx_bound, d1⟩ := division_approximation_in_valuation_ring dynamical_system e1_homogeneous h_w_le_n ((le_max_left _ _).trans_eq hπ.symm) (r1.trans (by rw [h_poincare]; exact hp))
    obtain ⟨pm_identity, f2, truncated_expansion, -, h_remainder_bound_2, d2⟩ := division_approximation_in_valuation_ring dynamical_system h_homogeneous_2 base_u_squared ((le_max_right _ _).trans_eq hπ.symm) (r2.trans (by rw [h_poincare]; exact hp))
    have key : (2 * al ^ 2 * π ^ 2) * (3 * ((C.z * total_scale) ^ 2 * q_bracket_bound ^ 2 - (C.x * (derivation_pair_in_closure * T)) ^ 2 * pm_identity ^ 2)) =
        -((2 ^ 2 * al ^ 3 * π) * ((C.z * total_scale) ^ 3 * q_bracket_bound - (C.x * (derivation_pair_in_closure * T)) ^ 3 * pm_identity) +
          (2 ^ 3 * al * π) * ((C.x * (derivation_pair_in_closure * T)) * (C.z * total_scale) ^ 2 * pm_identity - (C.z * total_scale) * (C.x * (derivation_pair_in_closure * T)) ^ 2 * q_bracket_bound) +
          (2 ^ 2 * π ^ 2) * ((C.z * total_scale) ^ 2 * pm_identity ^ 2 - (C.x * (derivation_pair_in_closure * T)) ^ 2 * q_bracket_bound ^ 2) +
          (2 ^ 2 * al * π ^ 3) * ((C.z * total_scale) * q_bracket_bound ^ 3 - (C.x * (derivation_pair_in_closure * T)) * pm_identity ^ 3) + π ^ 4 * (q_bracket_bound ^ 4 - pm_identity ^ 4)) := by
      rw [aeval_valuation_one_preserved, truncated_expansion] at e
      unfold quartic_resultant_poly at e
      linear_combination e
    have h_c6_eq : element_in_image_of_embedding (2 * al ^ 2 * π ^ 2) := ((element_in_image_of_embedding.unit_of_nat 2).mul (mv_poly_add_coeff.pow 2)).mul (dynamical_system.pow 2)
    have main_result_24 : cross_pair_norm (2 * al ^ 2 * π ^ 2) = cross_pair_norm al ^ 2 * cross_pair_norm π ^ 2 / 2 := by
      rw [((element_in_image_of_embedding.unit_of_nat 2).mul (mv_poly_add_coeff.pow 2)).valuation_mul_nonneg, (element_in_image_of_embedding.unit_of_nat 2).valuation_mul_nonneg, norm_pow_valuation_derivation_core, norm_pow_valuation_derivation_core, C.norm_of_two_eq_half]; ring
    have u1 : ∀ g, cross_pair_norm ((2 ^ 2 * al ^ 3 * π) * g) < cross_pair_norm al ^ 2 * cross_pair_norm π ^ 2 / 2 := fun g => by
      refine (valuation_mul_le_left _ _).trans_lt ?_
      rw [(((element_in_image_of_embedding.unit_of_nat 2).pow 2).mul (mv_poly_add_coeff.pow 3)).valuation_mul_nonneg, ((element_in_image_of_embedding.unit_of_nat 2).pow 2).valuation_mul_nonneg, norm_pow_valuation_derivation_core, norm_pow_valuation_derivation_core, C.norm_of_two_eq_half]
      linarith only [(real_inequality_chain_for_s_m s0 pfaffian_as_determinant_of_submatrix main_theorem_chain_3_main_implication_chains hp aeval_homogeneous_scaling_span_integrality_transcendence (norm_le_one_valuation_derivation_core π)).1]
    have primrec_snd_unpair : ∀ g, cross_pair_norm ((2 ^ 3 * al * π) * g) < cross_pair_norm al ^ 2 * cross_pair_norm π ^ 2 / 2 := fun g => by
      refine (valuation_mul_le_left _ _).trans_lt ?_
      rw [(((element_in_image_of_embedding.unit_of_nat 2).pow 3).mul mv_poly_add_coeff).valuation_mul_nonneg, ((element_in_image_of_embedding.unit_of_nat 2).pow 3).valuation_mul_nonneg, norm_pow_valuation_derivation_core, C.norm_of_two_eq_half]
      linarith only [(real_inequality_chain_for_s_m s0 pfaffian_as_determinant_of_submatrix main_theorem_chain_3_main_implication_chains hp aeval_homogeneous_scaling_span_integrality_transcendence (norm_le_one_valuation_derivation_core π)).2.1]
    have witt_vector_generator_root_height_bounds_3_2 : ∀ g, cross_pair_norm ((2 ^ 2 * π ^ 2) * g) < cross_pair_norm al ^ 2 * cross_pair_norm π ^ 2 / 2 := fun g => by
      refine (valuation_mul_le_left _ _).trans_lt ?_
      rw [((element_in_image_of_embedding.unit_of_nat 2).pow 2).valuation_mul_nonneg, norm_pow_valuation_derivation_core, norm_pow_valuation_derivation_core, C.norm_of_two_eq_half]
      linarith only [(real_inequality_chain_for_s_m s0 pfaffian_as_determinant_of_submatrix main_theorem_chain_3_main_implication_chains hp aeval_homogeneous_scaling_span_integrality_transcendence (norm_le_one_valuation_derivation_core π)).2.2.1]
    have u4 : ∀ g, cross_pair_norm ((2 ^ 2 * al * π ^ 3) * g) < cross_pair_norm al ^ 2 * cross_pair_norm π ^ 2 / 2 := fun g => by
      refine (valuation_mul_le_left _ _).trans_lt ?_
      rw [(((element_in_image_of_embedding.unit_of_nat 2).pow 2).mul mv_poly_add_coeff).valuation_mul_nonneg, ((element_in_image_of_embedding.unit_of_nat 2).pow 2).valuation_mul_nonneg, norm_pow_valuation_derivation_core, norm_pow_valuation_derivation_core, C.norm_of_two_eq_half]
      linarith only [(real_inequality_chain_for_s_m s0 pfaffian_as_determinant_of_submatrix main_theorem_chain_3_main_implication_chains hp aeval_homogeneous_scaling_span_integrality_transcendence (norm_le_one_valuation_derivation_core π)).2.2.2.1]
    have h_snd_bound : ∀ g, cross_pair_norm (π ^ 4 * g) < cross_pair_norm al ^ 2 * cross_pair_norm π ^ 2 / 2 := fun g => by
      refine (valuation_mul_le_left _ _).trans_lt ?_
      rw [norm_pow_valuation_derivation_core]
      linarith only [(real_inequality_chain_for_s_m s0 pfaffian_as_determinant_of_submatrix main_theorem_chain_3_main_implication_chains hp aeval_homogeneous_scaling_span_integrality_transcendence (norm_le_one_valuation_derivation_core π)).2.2.2.2]
    have hw : cross_pair_norm (3 * ((C.z * total_scale) ^ 2 * q_bracket_bound ^ 2 - (C.x * (derivation_pair_in_closure * T)) ^ 2 * pm_identity ^ 2)) < 1 := by
      refine h_c6_eq.valuation_lt_of_unit_mul ?_
      rw [key, norm_neg_eq_norm_valuation_derivation_core, main_result_24]
      exact valuation_add_lt_max (valuation_add_lt_max (valuation_add_lt_max (valuation_add_lt_max (u1 _) (primrec_snd_unpair _)) (witt_vector_generator_root_height_bounds_3_2 _)) (u4 _)) (h_snd_bound _)
    obtain ⟨R, -⟩ := C.red [] trivial
    have v := R.root
    have e0 := R.z hw v
    have h_finrank_sum_eq := R.z d1 v
    have finrank_dual_sum := R.z d2 v
    have h_rho_v_zero : R.ρ v (2 : A) = 0 := R.z (by rw [C.norm_of_two_eq_half]; norm_num) v
    have real_inequality_convexity : R.ρ v (3 : A) = 1 := by
      rw [show (3 : A) = 1 + 2 by norm_num, map_add, map_one, h_rho_v_zero, add_zero]
    obtain ⟨ex, int_mv_polynomial_eval⟩ := rho_fixes_nearby_elements C hx hz R v
    simp only [map_sub, map_mul, map_pow, ex, int_mv_polynomial_eval, one_mul, real_inequality_convexity] at e0 h_finrank_sum_eq finrank_dual_sum
    rw [sub_eq_zero.1 h_finrank_sum_eq, sub_eq_zero.1 finrank_dual_sum] at e0
    have ratio_bilinear_derivation_difference := (R.G v).sq_eq_sq_implies_eq_quartic_decomposition_identities (x := R.ρ v total_scale * (R.ρ v f1 * R.ρ v total_scale))
      (y := R.T v * (R.ρ v derivation_pair_in_closure * R.T v) * (R.ρ v f2 * (R.T v * (R.ρ v derivation_pair_in_closure * R.T v)))) (by linear_combination e0)
    have n1 : R.ρ v derivation_pair_in_closure ≠ 0 := R.nz c1 (eighth_root_neg_one_valuation h1) v
    have norm_of_two_eq_half : R.ρ v total_scale ≠ 0 := R.nz c2 (eighth_root_neg_one_valuation h2) v
    have drop_first_var_aeval := valuation_structure_valuation_derivation_core.zero_2 (y := R.ρ v total_scale ^ 2 * R.ρ v f1) (x := R.ρ v derivation_pair_in_closure ^ 2 * R.ρ v f2) (R.theta_diff_in_valuation_subring v) (valuation_structure_valuation_derivation_core.Top_t_pow_t 4)
      (valuation_structure_valuation_derivation_core.H.case_analysis_map (mul_mem (pow_mem (data_struct.case_analysis_map (R := R) c1 v) 2) (data_struct.case_analysis_map (R := R) h_remainder_bound_2 v)))
      (valuation_structure_valuation_derivation_core.H.case_analysis_map (mul_mem (pow_mem (data_struct.case_analysis_map (R := R) c2 v) 2) (data_struct.case_analysis_map (R := R) h_approx_bound v))) (by linear_combination ratio_bilinear_derivation_difference)
      (by norm_num)
    have product_le_c_m_sq_one_le_cm := (mul_eq_zero.1 drop_first_var_aeval).resolve_left (pow_ne_zero 2 n1)
    have product_le_c_m_sq_both_le_m : R.ρ v total_scale ^ 2 * R.ρ v f1 = 0 := by linear_combination ratio_bilinear_derivation_difference + (R.T v) ^ 4 * R.ρ v derivation_pair_in_closure ^ 2 * product_le_c_m_sq_one_le_cm
    have k1' := (mul_eq_zero.1 product_le_c_m_sq_both_le_m).resolve_left (pow_ne_zero 2 norm_of_two_eq_half)
    have l1 : cross_pair_norm q_bracket_bound < 1 := by
      have := valuation_add_lt_max d1 ((valuation_mul_le_left f1 (C.z * total_scale)).trans_lt (R.scale_selection_lt_one f1 h_approx_bound v k1'))
      rwa [sub_add_cancel] at this
    have height_2_decomposition : cross_pair_norm pm_identity < 1 := by
      have := valuation_add_lt_max d2 ((valuation_mul_le_left f2 (C.x * (derivation_pair_in_closure * T))).trans_lt (R.scale_selection_lt_one f2 h_remainder_bound_2 v product_le_c_m_sq_one_le_cm))
      rwa [sub_add_cancel] at this
    have m1 : cross_pair_norm product_manifold_block_decomposition < cross_pair_norm π := by rw [aeval_valuation_one_preserved]; exact dynamical_system.lower_tail_sup pi_ne_zero_3 l1
    have max_val_second_pair : cross_pair_norm matrix_auxiliary_linear_relation_existence < cross_pair_norm π := by rw [truncated_expansion]; exact dynamical_system.lower_tail_sup pi_ne_zero_3 height_2_decomposition
    have := max_lt m1 max_val_second_pair
    rw [← hπ] at this
    exact lt_irrefl _ this

end
end bounded_height_framework.valuation_derivation_core
