import Proofs.matrix_rat_complex_coercion
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.growth_bound_def
open Matrix Complex matrix_quadratic_form_bounds Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution)
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out bounded_by_iterated relation_path_of_length weight_split_data compatible_family_truncated_gauge_approximation sub_module_closure_inductive Eqv conjugated_representation)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open matrix_quadratic_form_bounds.number_theoretic_transfer.G

def main_bounded_result (T : triplet_structure (g + r)) : theta_series_lie_algebra.is_product_function g r ℂ := fromRows (twist_unit T) 0
def solve_linear_system (P : Fin r → Fin r → matrix_over g ℂ) (b : theta_series_lie_algebra.is_product_function g r ℂ) (T : triplet_structure (g + r)) : Matrix (Fin g) (Fin r) ℂ :=
  tau_matrix (delta_i T) * (main_bounded_result T - b - cauchy_approximation P (main_bounded_result T - b))
def zmod_two (P : Fin r → Fin r → matrix_over g ℂ) (b : theta_series_lie_algebra.is_product_function g r ℂ) (c : neighborhood_structure r ℂ) (T : triplet_structure (g + r)) : neighborhood_structure r ℂ :=
  T.submatrix (Fin.natAdd g) (Fin.natAdd g) - c + (2 : ℂ)⁻¹ • make_tuple (main_bounded_result T - b) (cauchy_approximation P (main_bounded_result T - b) + b)

theorem submatrix_real_part_identity (τ : triplet_structure g) (v : theta_series_lie_algebra.is_product_function g r ℝ) (s : triplet_structure r) : twist_unit (scaled_y0 τ v s) = tau_matrix τ * real_cast_bound_at_level v := by
  ext i j
  simp [twist_unit, scaled_y0]
theorem row_extension_split (v : theta_series_lie_algebra.is_product_function g r ℝ) : real_cast_bound_at_level v = fromRows (real_cast_bound_at_level v.toRows₁) (real_cast_bound_at_level v.toRows₂) := by ext (i | i) j <;> rfl
theorem symm_adjugate_relation {τ : triplet_structure g} (h : τ.IsSymm) : tau_matrix τ = (extract_row_from_torus τ)ᵀ * J (Fin g) ℂ := by
  rw [extract_row_from_torus, transpose_fromRows, Matrix.J, fromCols_mul_fromBlocks, h.eq, tau_matrix]
  simp
theorem commuting_element_orthogonality (l1 : inverse_sq_list) {τ : triplet_structure g} (h : τ ∈ symm_implies g) {x : matrix_over g ℝ} (hx : cast_to_complex τ * x = x * cast_to_complex τ) :
    tau_matrix τ * real_cast_bound_at_level x * extract_row_from_torus τ = 0 := by
  obtain ⟨-, h2, -, -, h5⟩ := (l1 g).1 τ h
  have e1 : real_cast_bound_at_level (cast_to_complex τ) * extract_row_from_torus τ = I • extract_row_from_torus τ := (h5 _).2 rfl
  have e2 : (real_cast_bound_at_level (cast_to_complex τ))ᵀ * J (Fin g) ℂ = -(J (Fin g) ℂ * real_cast_bound_at_level (cast_to_complex τ)) := by
    have := congrArg real_cast_bound_at_level h2
    rw [combined_condition_additive, complexify_preserves_matrix_mul, complexify_preserves_matrix_mul, show real_cast_bound_at_level (J (Fin g) ℝ) = J (Fin g) ℂ from map_j_ideal ofRealHom,
      show real_cast_bound_at_level (0 : matrix_over g ℝ) = 0 by ext; simp [real_cast_bound_at_level]] at this
    exact eq_neg_of_add_eq_zero_left this
  have g_inverse_lipschitz : tau_matrix τ * real_cast_bound_at_level (cast_to_complex τ) = -(I • tau_matrix τ) := by
    rw [symm_adjugate_relation h.1, ← Matrix.smul_mul, ← transpose_smul, ← e1, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, e2,
      Matrix.mul_neg, neg_neg]
  have eventually_property_c_at_top := congrArg (fun y => tau_matrix τ * real_cast_bound_at_level y * extract_row_from_torus τ) hx
  simp only [complexify_preserves_matrix_mul] at eventually_property_c_at_top
  rw [← Matrix.mul_assoc, g_inverse_lipschitz, ← Matrix.mul_assoc, Matrix.mul_assoc _ (real_cast_bound_at_level (cast_to_complex τ)), e1, Matrix.neg_mul, Matrix.neg_mul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, neg_eq_iff_add_eq_zero, ← add_smul] at eventually_property_c_at_top
  exact (smul_eq_zero.1 eventually_property_c_at_top).resolve_left (by rw [← two_mul]; exact mul_ne_zero two_ne_zero I_ne_zero)

theorem to_transfer_data (l1 : inverse_sq_list) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) (P : Fin r → Fin r → matrix_over g ℚ)
    (hP : ∀ j k, cast_to_complex (delta_i T) * map_to_real_x (P j k) = map_to_real_x (P j k) * cast_to_complex (delta_i T)) (b : theta_series_lie_algebra.is_product_function g r ℂ) (c : neighborhood_structure r ℂ) :
    solve_linear_system (fun j k => le_pow_base_bound (P j k)) b T = tau_matrix (delta_i T) * (real_cast_bound_at_level (abs_ev T) - b - bilinear_form_from_matrix_linear_map (fun j k => le_pow_base_bound (P j k)) (real_cast_bound_at_level (abs_ev T) - b)) ∧
    (bilinear_form_from_matrix_linear_map (fun j k => le_pow_base_bound (P j k)) (real_cast_bound_at_level (abs_ev T) - b) = real_cast_bound_at_level (abs_ev T) - b → ∃ f, zmod_two (fun j k => le_pow_base_bound (P j k)) b c T =
      at_5 T - (c + (2 : ℂ)⁻¹ • bilinear_form_from_column ℂ b (real_cast_bound_at_level (abs_ev T))) -
        (2 : ℂ)⁻¹ • bilinear_form_from_column ℂ (real_cast_bound_at_level (abs_ev T) - b) (bilinear_form_from_matrix_linear_map (fun j k => le_pow_base_bound (P j k)) f)) := by
  have hτ : delta_i T ∈ symm_implies g := hT.2
  have hz : twist_unit T = tau_matrix (delta_i T) * real_cast_bound_at_level (abs_ev T) := by
    conv_lhs => rw [← ((ad_J_is_idempotent_cubed g r).1 T hT).1]
    exact submatrix_real_part_identity _ _ _
  have h1 : main_bounded_result T = real_cast_bound_at_level (abs_ev T) - extract_row_from_torus (delta_i T) * real_cast_bound_at_level (abs_ev T).toRows₂ := by
    rw [main_bounded_result, hz, tau_matrix, extract_row_from_torus, fromRows_mul]
    conv_lhs => rw [row_extension_split, fromCols_mul_fromRows]
    ext (i | i) j
    · simp only [fromRows_apply_inl, Matrix.one_mul, Matrix.neg_mul, Matrix.sub_apply, ← sub_eq_add_neg]; rfl
    · simp only [fromRows_apply_inr, Matrix.one_mul, Matrix.sub_apply, Matrix.zero_apply]; exact (sub_self _).symm
  have h2 : tau_matrix (delta_i T) * (extract_row_from_torus (delta_i T) * real_cast_bound_at_level (abs_ev T).toRows₂) = 0 := by
    rw [← Matrix.mul_assoc, tau_matrix, extract_row_from_torus, fromCols_mul_fromRows]
    simp
  have h3 : tau_matrix (delta_i T) * bilinear_form_from_matrix_linear_map (fun j k => le_pow_base_bound (P j k)) (extract_row_from_torus (delta_i T) * real_cast_bound_at_level (abs_ev T).toRows₂) = 0 := by
    change tau_matrix (delta_i T) * cauchy_approximation _ _ = 0
    simp only [cauchy_approximation, Matrix.mul_sum, ← Matrix.mul_assoc, ← complexify_rational_matrix, commuting_element_orthogonality l1 hτ (hP _ _), Matrix.zero_mul,
      Finset.sum_const_zero]
  have h4 : T.submatrix (Fin.natAdd g) (Fin.natAdd g) = at_5 T - (2 : ℂ)⁻¹ • bilinear_form_from_column ℂ (main_bounded_result T) (real_cast_bound_at_level (abs_ev T)) := by
    rw [← bilinear_map_equality, make_tuple, main_bounded_result, row_extension_split, symplectic_form_from_rows, symplectic_form_from_rows, at_5]
    simp
  have h5 : bilinear_form_from_column ℂ (extract_row_from_torus (delta_i T) * real_cast_bound_at_level (abs_ev T).toRows₂)
      (bilinear_form_from_matrix_linear_map (fun j k => le_pow_base_bound (P j k)) (extract_row_from_torus (delta_i T) * real_cast_bound_at_level (abs_ev T).toRows₂)) = 0 :=
    bracket_right_zero (by rw [transpose_mul, Matrix.mul_assoc _ (extract_row_from_torus _)ᵀ, ← symm_adjugate_relation hτ.1, Matrix.mul_assoc, h3, Matrix.mul_zero])
  have reduction_coordinate_height_dichotomy : main_bounded_result T - b = real_cast_bound_at_level (abs_ev T) - b - extract_row_from_torus (delta_i T) * real_cast_bound_at_level (abs_ev T).toRows₂ := by rw [h1]; abel
  refine ⟨?_, fun h => ⟨extract_row_from_torus (delta_i T) * real_cast_bound_at_level (abs_ev T).toRows₂, ?_⟩⟩
  · change tau_matrix _ * (_ - bilinear_form_from_matrix_linear_map _ _) = _
    rw [reduction_coordinate_height_dichotomy, map_sub _ (real_cast_bound_at_level (abs_ev T) - b)]
    simp only [Matrix.mul_sub, h2, h3, sub_zero]
  · change _ - c + _ • bilinear_form_from_column ℂ _ (bilinear_form_from_matrix_linear_map _ _ + b) = _
    rw [h4, reduction_coordinate_height_dichotomy, map_sub (bilinear_form_from_matrix_linear_map _) (real_cast_bound_at_level (abs_ev T) - b), h, h1]
    simp only [map_sub, map_add, LinearMap.sub_apply, bracket_self_zero_bounded_integer_lifts_and_rational_submodules, h5]
    module

theorem height_bound_commuting_element (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) {τ : triplet_structure g} (h : τ ∈ symm_implies g) (x : theta_series_lie_algebra.is_product_function g r ℝ) {X η : ℝ} (hX : 2 ≤ X) (hg : (g : ℝ) ≤ X)
    (hη : 0 ≤ η) (hc : shift_le_out X (cast_to_complex τ)) (hz : shift_le_out η (tau_matrix τ * real_cast_bound_at_level x)) : shift_le_out (X ^ 3 * η) (real_cast_bound_at_level x) := by
  obtain ⟨-, h1, h2, -⟩ := (ad_J_is_idempotent_cubed g r).2.1 τ h x 0 isSymm_zero
  rw [abs_ev, h1, submatrix_real_part_identity, ← Matrix.mul_assoc] at h2
  have a1 : shift_le_out η ((tau_matrix τ * real_cast_bound_at_level x).map re) := fun i j => (abs_re_le_norm _).trans (hz i j)
  have a2 : shift_le_out η ((tau_matrix τ * real_cast_bound_at_level x).map im) := fun i j => (abs_im_le_norm _).trans (hz i j)
  have a3 : Fintype.card (Fin g) * (X * η) ≤ X * (X * η) :=
    mul_le_mul_of_nonneg_right (by simpa using hg) (by positivity)
  have a_le_t_minus_invR_times_J_with_Q : η + X * (X * η) ≤ X ^ 3 * η := by
    have : 1 + X * X ≤ X ^ 3 := by nlinarith
    nlinarith
  refine entrywise_bound_ofReal_iff.2 ?_
  rw [← h2]
  rintro (i | i) j
  · exact (entrywise_bound_sub_group_action_estimates a1 (mul_closed_in (x := τ.map re * (τ.map im)⁻¹) (fun a b => hc (.inl a) (.inl b)) a2) i j).trans
      (by linarith)
  · exact (entrywise_bound_neg_group_action_estimates (mul_closed_in (x := (τ.map im)⁻¹) (fun a b => hc (.inr a) (.inl b)) a2) i j).trans (by linarith)

theorem height_bound_matrix_operations {X : ℝ} (hX : 2 ≤ X) (hg : (Fintype.card (fin_g_coproduct g) : ℝ) ≤ X) (hr : (Fintype.card (Fin r) : ℝ) ≤ X)
    {P : Fin r → Fin r → matrix_over g ℂ} {b : theta_series_lie_algebra.is_product_function g r ℂ} {c : neighborhood_structure r ℂ} {T : triplet_structure (g + r)} (hP : ∀ j k, shift_le_out (X ^ 1) (P j k))
    (hb : shift_le_out (X ^ 1) b) (hc : shift_le_out (X ^ 1) c) (hT : shift_le_out (X ^ 1) T) : shift_le_out (X ^ 10) (solve_linear_system P b T) ∧ shift_le_out (X ^ 14) (zmod_two P b c T) := by
  have h0 : (1 : ℝ) ≤ X ^ 1 := by linarith [pow_one X]
  have hz : shift_le_out (X ^ 1) (main_bounded_result T) := by
    rintro (i | i) j
    · exact hT _ _
    · exact norm_zero.le.trans (by linarith)
  have hy : shift_le_out (X ^ 2) (main_bounded_result T - b) := bound_mono_real (entrywise_bound_sub_group_action_estimates hz hb) (double_pow_le_next_pow_diophantine_bounded_span hX 1)
  have hs : ∀ j k : Fin r, shift_le_out (X ^ 0) (single k j (1 : ℂ)) := fun j k a b => by
    simp only [single, Matrix.of_apply]
    split_ifs <;> simp
  have ha : shift_le_out (X ^ 7) (cauchy_approximation P (main_bounded_result T - b)) :=
    complex_entry_bound_sum hX hr fun j => complex_entry_bound_sum hX hr fun k => complex_entry_bound_mul hX hr (complex_entry_bound_mul hX hg (hP j k) hy) (hs j k)
  have ho : shift_le_out (X ^ 1) (tau_matrix (delta_i T)) := by
    rintro i (j | j)
    · exact (norm_bound_identity i j).trans h0
    · exact (norm_neg _).le.trans (hT _ _)
  have left_kernel_of_one_minus_eps : shift_le_out (X ^ 0) (J (Fin g) ℂ) := by
    rw [pow_zero]
    rintro (i | i) (j | j)
    · exact norm_zero.le.trans zero_le_one
    · exact entrywise_bound_neg_group_action_estimates norm_bound_identity i j
    · exact norm_bound_identity i j
    · exact norm_zero.le.trans zero_le_one
  have hq : shift_le_out (X ^ 8) (cauchy_approximation P (main_bounded_result T - b) + b) := bound_mono_real (entrywise_bound_add_group_action_estimates ha (complex_entry_bound_monotone_exponent hX hb (by norm_num))) (double_pow_le_next_pow_diophantine_bounded_span hX 7)
  have hk : shift_le_out (X ^ 13) (make_tuple (main_bounded_result T - b) (cauchy_approximation P (main_bounded_result T - b) + b)) :=
    bound_mono_real (entrywise_bound_sub_group_action_estimates (complex_entry_bound_mul hX hg (complex_entry_bound_mul hX hg (entrywise_bound_transpose_group_action_estimates hq) left_kernel_of_one_minus_eps) hy) (complex_entry_bound_mul hX hg (complex_entry_bound_mul hX hg (entrywise_bound_transpose_group_action_estimates hy) left_kernel_of_one_minus_eps) hq))
      (double_pow_le_next_pow_diophantine_bounded_span hX 12)
  refine ⟨complex_entry_bound_mul hX hg ho (bound_mono_real (entrywise_bound_sub_group_action_estimates (complex_entry_bound_monotone_exponent hX hy (by norm_num)) ha) (double_pow_le_next_pow_diophantine_bounded_span hX 7)),
    bound_mono_real (entrywise_bound_add_group_action_estimates (complex_entry_bound_monotone_exponent hX (bound_mono_real (entrywise_bound_sub_group_action_estimates (fun i j => hT _ _) hc) (double_pow_le_next_pow_diophantine_bounded_span hX 1)) (by norm_num))
      fun i j => le_trans ?_ (hk i j)) (double_pow_le_next_pow_diophantine_bounded_span hX 13)⟩
  rw [Matrix.smul_apply, norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)

theorem polynomial_maps_are_polynomials (P : Fin r → Fin r → matrix_over g ℂ) (b : theta_series_lie_algebra.is_product_function g r ℂ) (c : neighborhood_structure r ℂ) : matrix_entry_bounded_approximation (solve_linear_system P b) ∧ matrix_entry_bounded_approximation (zmod_two P b c) := by
  have hz : matrix_entry_bounded_approximation (main_bounded_result : triplet_structure (g + r) → _) := by
    rintro (i | i) j
    · exact fun _ h => h _ _
    · exact fun _ _ => differentiable_const _
  have hy := hz.sub_2 (matrix_entry_bounded_approximation.const b)
  have ha : matrix_entry_bounded_approximation fun T : triplet_structure (g + r) => cauchy_approximation P (main_bounded_result T - b) :=
    matrix_entry_bounded_approximation.height_sum_le_bounded_arithmetic_instances_3 fun j => matrix_entry_bounded_approximation.height_sum_le_bounded_arithmetic_instances_3 fun k => ((matrix_entry_bounded_approximation.const (P j k)).mul hy).mul (matrix_entry_bounded_approximation.const _)
  have ho : matrix_entry_bounded_approximation fun T : triplet_structure (g + r) => tau_matrix (delta_i T) := by
    rintro i (j | j)
    · exact fun _ _ => differentiable_const _
    · exact fun _ h => (h _ _).neg
  have hq := ha.add (matrix_entry_bounded_approximation.const b)
  exact ⟨ho.mul (hy.sub_2 ha), ((matrix_entry_bounded_approximation.sub' _ _).sub_2 (matrix_entry_bounded_approximation.const c)).add
    ((((hq.transpose_2.mul (matrix_entry_bounded_approximation.const _)).mul hy).sub_2 ((hy.transpose_2.mul (matrix_entry_bounded_approximation.const _)).mul hq)).smul _)⟩

theorem good_filter (choice_q_H_pi_bound : symplectic_action_axiom) (double_poly_map : symplectic_embedding_axioms) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) (galois_division_valuation : complex_conjugation_axioms) (galois_analytic_div : symplectic_action_axioms_theta_series_lie_algebra) (stabilizer_axioms : stabilizer_classification_axioms) : membership_characterization_diophantine_bounded_span := by
  intro g r b c 𝔥 B L 𝔮 hc ht hj T hT
  obtain ⟨e0, hs, -⟩ := (ad_J_is_idempotent_cubed g r).1 T hT
  have hα : stabilizes_low_vectors (six_zero_instance 1 b c) := (((double_poly_map g r).1 ℚ).1 _).2 ⟨1, one_mem _, b, c, hc, rfl⟩
  have hs' : (at_5 T - real_cast_bound_at_level (map_to_real_x c + (2 : ℝ)⁻¹ • make_tuple (map_to_real_x b) (abs_ev T))).IsSymm := by
    refine hs.sub (IsSymm.map ((hc.map _).add (IsSymm.smul ?_ _)) _)
    simp only [Matrix.IsSymm, make_tuple, transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_assoc]
    abel
  obtain ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ := (ad_J_is_idempotent_cubed g r).2.1 (delta_i T) hT.2 (abs_ev T - map_to_real_x b) _ hs'
  have e1 := ackermann_bound_by_A 1 (one_mem _) b c hc
  have t1 : toR (1 : matrix_over g ℚ) = 1 := Matrix.map_one _ (by simp) (by simp)
  rw [((choice_q_H_pi_bound g).2.2.1 _).1, t1, Matrix.one_mul, sub_add_cancel, bilinear_map_equality _ (abs_ev T - map_to_real_x b), map_sub, bracket_self_zero_bounded_integer_lifts_and_rational_submodules, sub_zero, ← bilinear_map_equality,
    sub_add_cancel, e0] at e1
  have e2 := (((stabilizer_axioms g r _ a1).2.1 𝔥 B L ht).1)
  rw [a2, a3, a_le_t_minus_invR_times_J_with_Q] at e2
  rw [← e2]
  have hu : IsUnit (six_zero_instance 1 b c).det := SymplecticGroup.symplectic_det hα.1
  constructor
  · intro h
    have hi := (galois_analytic_div g r _ hα).1
    have := (((galois_analytic_div g r _ hi).2.2.2 𝔮 (mk true 𝔥 B L) fun A => by
      rw [hj, nonsing_inv_nonsing_inv _ hu, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hu,
        Matrix.one_mul, Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]).2.2 T hT).2.1 h
    rw [← congrArg (mobius_transform_matrix_quadratic_form_bounds (six_zero_instance 1 b c)⁻¹) e1, ← ((galois_division_valuation g r _ a1).2.2.2 _ hα).2.2 _ hi, nonsing_inv_mul _ hu,
      ((choice_q_H_pi_bound (g + r)).2.2.1 _).1] at this
    exact this
  · intro h
    have := (((galois_analytic_div g r _ hα).2.2.2 _ _ hj).2.2 _ a1).2.1 h
    rwa [e1] at this

end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.growth_bound_def
