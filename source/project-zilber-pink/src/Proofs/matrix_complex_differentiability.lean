import Mathlib
import Proofs.holomorphic_domain_equivalence
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation
open Matrix Complex
open W hiding exists_good_decomposition_basis_existence_decomposition all_decomposable bounded_element_approximation parametric_transfer_property bounded_element_norm_inequality step_5_property morphism_data_spectral_diophantine_framework existence_of_galois_span_family dimension_bound_statement linear_independence_span_bound transfer_property_matrix_determinant_diophantine_approximation extension_rank_statement main_hypothesis_bundle_patching_and_fixed_points algebraic_closure derivation_galois_valuation_integrality projections_sum_norm_bound norm_lower_bound_polynomial_coefficients jet_extension_local
open matrix_entrywise_analytic_complex_structure_analytic_matrices (shift_le_out integer_cast_bound_at_level uniformly_expressible_family inner_product_of_Z_up proj_second_component)
open MeasureTheory Metric

theorem finset_sum_differentiable {m : ℕ} {ι : Type} (u : Finset ι) (F : ι → (Fin m → ℂ) → ℂ)
    (h : ∀ i, Differentiable ℂ (F i)) : Differentiable ℂ (fun Z => ∑ i ∈ u, F i Z) := by
  have := Differentiable.sum (u := u) (A := F) (fun i _ => h i)
  convert this using 1
  ext Z
  simp [Finset.sum_apply]

theorem finset_prod_differentiable_matrix_determinant_diophantine_approximation {m : ℕ} {ι : Type} (u : Finset ι) (F : ι → (Fin m → ℂ) → ℂ)
    (h : ∀ i, Differentiable ℂ (F i)) : Differentiable ℂ (fun Z => ∏ i ∈ u, F i Z) := by
  classical
  refine Finset.induction_on u (by simp only [Finset.prod_empty]; exact differentiable_const _) ?_
  intro a s ha ih
  simp only [Finset.prod_insert ha]
  exact (h a).mul ih

theorem matrix_left_mult_differentiable {m : ℕ} (C : sq_matrix m ℂ) (A : (Fin m → ℂ) → sq_matrix m ℂ)
    (hA : ∀ i j, Differentiable ℂ (fun Z => A Z i j)) (i j : Fin m) :
    Differentiable ℂ (fun Z => (C * A Z) i j) := by
  simp only [Matrix.mul_apply]
  exact finset_sum_differentiable _ (fun l Z => C i l * A Z l j) (fun l => (hA l j).const_mul _)

theorem matrix_right_mult_differentiable {m : ℕ} (C : sq_matrix m ℂ) (A : (Fin m → ℂ) → sq_matrix m ℂ)
    (hA : ∀ i j, Differentiable ℂ (fun Z => A Z i j)) (i j : Fin m) :
    Differentiable ℂ (fun Z => (A Z * C) i j) := by
  simp only [Matrix.mul_apply]
  exact finset_sum_differentiable _ (fun l Z => A Z i l * C l j) (fun l => (hA i l).mul_const _)

theorem matrix_product_differentiable_matrix_determinant_diophantine_approximation {m : ℕ} (A B : (Fin m → ℂ) → sq_matrix m ℂ)
    (hA : ∀ i j, Differentiable ℂ (fun Z => A Z i j)) (hB : ∀ i j, Differentiable ℂ (fun Z => B Z i j)) (i j : Fin m) :
    Differentiable ℂ (fun Z => (A Z * B Z) i j) := by
  simp only [Matrix.mul_apply]
  exact finset_sum_differentiable _ (fun l Z => A Z i l * B Z l j) (fun l => (hA i l).mul (hB l j))

theorem matrix_det_differentiable_matrix_determinant_diophantine_approximation {m : ℕ} (A : (Fin m → ℂ) → sq_matrix m ℂ)
    (hA : ∀ i j, Differentiable ℂ (fun Z => A Z i j)) : Differentiable ℂ (fun Z => (A Z).det) := by
  simp only [Matrix.det_apply']
  exact finset_sum_differentiable _ (fun σ Z => ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A Z (σ i) i)
    (fun σ => (finset_prod_differentiable_matrix_determinant_diophantine_approximation _ (fun i Z => A Z (σ i) i) (fun i => hA _ _)).const_mul _)

theorem ad_entry_differentiable (D : data_bundle_almost_complex_lattice_automorphic) (i j : Fin D.n) : Differentiable ℂ (fun Z : vec_2 D.n ℂ => ad D.L ℂ Z i j) := by
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact finset_sum_differentiable _ (fun l Z => Z l * ((D.L.c l).map (Int.cast : ℤ → ℂ)) i j) (fun l => (differentiable_apply l).mul_const _)

theorem e2_entry_differentiable (D : data_bundle_almost_complex_lattice_automorphic) (i j : Fin D.n) : Differentiable ℂ (fun Z : vec_2 D.n ℂ => D.e2 Z i j) := by
  have h2 : ∀ i j, Differentiable ℂ (fun Z : vec_2 D.n ℂ => (ad D.L ℂ Z ^ 2) i j) := by
    intro i j
    simp only [sq]
    exact matrix_product_differentiable_matrix_determinant_diophantine_approximation _ _ (ad_entry_differentiable D) (ad_entry_differentiable D) i j
  simp only [data_bundle_almost_complex_lattice_automorphic.e2, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact ((differentiable_const _).add (ad_entry_differentiable D i j)).add ((h2 i j).const_mul _)

theorem of_map_2 (D : data_bundle_almost_complex_lattice_automorphic) (M : sq_matrix D.n ℂ) : D.smooth_decay_condition (fun x => D.twisted_determinant M x) := by
  refine ⟨fun Z => (D.filter_add_step D.y₀ * M * D.e2 Z * D.filter_add_step D.y₀ + (1 - D.filter_add_step D.y₀)).det, ?_, fun y _ => rfl⟩
  apply Differentiable.differentiableOn
  apply matrix_det_differentiable_matrix_determinant_diophantine_approximation
  intro i j
  simp only [Matrix.add_apply]
  exact (matrix_right_mult_differentiable _ _ (matrix_left_mult_differentiable _ _ (e2_entry_differentiable D)) i j).add (differentiable_const _)

theorem kernel_power_identity (D : data_bundle_almost_complex_lattice_automorphic) (k : ℕ) (f : vec_2 D.n ℝ → ℂ) (x y : vec_2 D.n ℝ)
    (left_kernel_of_one_minus_eps : D.twisted_determinant (proj_second_component D y) x ≠ 0) (hg : 0 < matrix_entrywise_analytic_complex_structure_analytic_matrices.inner_product_of_Z_up D y) :
    p_adic_norm_formula D k f x = ‖f x * D.twisted_determinant (proj_second_component D y) x ^ k / ((√(matrix_entrywise_analytic_complex_structure_analytic_matrices.inner_product_of_Z_up D y ^ k) : ℝ) : ℂ)‖ * √(t_pow_r_eq D x y ^ k) := by
  have j_squared_eq_neg_one : 0 < ‖D.twisted_determinant (proj_second_component D y) x‖ := norm_pos_iff.2 left_kernel_of_one_minus_eps
  have hgx : 0 ≤ matrix_entrywise_analytic_complex_structure_analytic_matrices.inner_product_of_Z_up D x := by
    show 0 ≤ ‖D.twisted_determinant (proj_second_component D x) x‖
    exact norm_nonneg _
  have hs : 0 < √(matrix_entrywise_analytic_complex_structure_analytic_matrices.inner_product_of_Z_up D y ^ k) := Real.sqrt_pos.2 (pow_pos hg k)
  unfold p_adic_norm_formula t_pow_r_eq
  rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  rw [div_pow, mul_pow, Real.sqrt_div' _ (pow_nonneg (sq_nonneg ‖D.twisted_determinant (proj_second_component D y) x‖) k),
    Real.sqrt_mul (pow_nonneg hgx k),
    show (‖D.twisted_determinant (proj_second_component D y) x‖ ^ 2) ^ k = (‖D.twisted_determinant (proj_second_component D y) x‖ ^ k) ^ 2 by ring,
    Real.sqrt_sq (pow_nonneg (norm_nonneg _) k)]
  field_simp

theorem one_plus_one_over_k_pow_bound (c₀ k : ℕ) (hk : 0 < k) : (1 + 1 / (k : ℝ)) ^ (c₀ * k) ≤ 3 ^ c₀ := by
  have h_ker_finrank_eq : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : 1 + 1 / (k : ℝ) ≤ Real.exp (1 / k) := by
    have := Real.add_one_le_exp (1 / (k : ℝ)); linarith
  have h2 : (1 + 1 / (k : ℝ)) ^ k ≤ 3 := by
    calc (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp (1 / k) ^ k := pow_le_pow_left₀ (by positivity) h1 k
      _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; congr 1; field_simp
      _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  rw [mul_comm, pow_mul]
  exact pow_le_pow_left₀ (by positivity) h2 c₀

theorem bernoulli_inequality_reciprocal (N : ℕ) {d : ℝ} (hd : 0 ≤ d) : 1 - N * d ≤ 1 / (1 + d) ^ N := by
  have h1 : (1 + d) ^ N ≤ Real.exp (N * d) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by have := Real.add_one_le_exp d; linarith) N
  have h2 : Real.exp (-(N * d)) ≤ 1 / (1 + d) ^ N := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) h1
  have h3 := Real.add_one_le_exp (-(N * d))
  linarith

theorem matrix_pos_def_on_domain (D : data_bundle_almost_complex_lattice_automorphic) {x : vec_2 D.n ℝ} (hx : x ∈ D.X) : (D.real_quadratic_operator x).PosDef := by
  have h1 : x ∈ special_mu_set D.L := connectedComponentIn_subset (special_mu_set D.L) D.y₀ hx
  simp only [special_mu_set, Set.mem_ofPred_eq] at h1
  exact h1.2

theorem quadratic_form_nonneg_matrix_determinant_diophantine_approximation_3 (D : data_bundle_almost_complex_lattice_automorphic) {x : vec_2 D.n ℝ} (hx : x ∈ D.X) (v : vec_2 D.n ℝ) : 0 ≤ evaluation_norm_bound D x v := by
  have h := (matrix_pos_def_on_domain D hx).posSemidef.dotProduct_mulVec_nonneg v
  simpa [evaluation_norm_bound] using h

set_option maxHeartbeats 1000000 in
theorem instance_matrix_determinant_diophantine_approximation_3 : main_implication_chain_1_matrix_determinant_diophantine_approximation_3 := by
  intro k_div_r_nonneg ackermann_growth n_hypothesis n
  obtain ⟨c₀, hc₀, hN⟩ := ackermann_growth n
  obtain ⟨c₁, hc₁, hC⟩ := n_hypothesis n
  refine ⟨c₁ + 2 * 3 ^ c₀ * c₁ + c₀ + 1, ?_⟩
  intro D h_clearable_product t k f r hRA h_norm_sq_nonneg hf hk hr homogeneous_poly_eval_bound_galois_valuation_analytic_structure x hx y hy nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation
  have cramer_rule_det : ((c₁ + 2 * 3 ^ c₀ * c₁ + c₀ + 1 : ℕ) : ℝ) = (c₁ : ℝ) + 2 * 3 ^ c₀ * c₁ + c₀ + 1 := by push_cast; ring
  rw [cramer_rule_det]
  have h_dist : y ∈ D.X := hy.1
  have x_eq_phi_zero : x ∈ D.X := hx.1
  have h_k_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_c1_le_max : (1 : ℝ) ≤ c₁ := by exact_mod_cast hc₁
  have c0_pos : (1 : ℝ) ≤ c₀ := by exact_mod_cast hc₀
  have h3 : (1 : ℝ) ≤ 3 ^ c₀ := one_le_pow₀ (by norm_num)
  have hnx : p_adic_norm_formula D k f x ≤ 1 := homogeneous_poly_eval_bound_galois_valuation_analytic_structure x hx
  have hny : p_adic_norm_formula D k f y ≤ 1 := homogeneous_poly_eval_bound_galois_valuation_analytic_structure y hy
  have nat_mul_height : 0 ≤ p_adic_norm_formula D k f x := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have norm_nonneg_shifted : 0 ≤ p_adic_norm_formula D k f y := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  by_cases h_det_norm_lower_bound : 1 ≤ ((c₁ : ℝ) + 2 * 3 ^ c₀ * c₁ + c₀ + 1) * k * r
  · exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  push Not at h_det_norm_lower_bound
  have spectrum_map_comp_3 : (1 : ℝ) ≤ (c₁ : ℝ) + 2 * 3 ^ c₀ * c₁ + c₀ + 1 := by
    have : (0 : ℝ) ≤ 2 * 3 ^ c₀ * c₁ := by positivity
    have : (0 : ℝ) ≤ c₁ := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ c₀ := Nat.cast_nonneg _
    linarith
  have boolean_weight : (1 : ℝ) ≤ ((c₁ : ℝ) + 2 * 3 ^ c₀ * c₁ + c₀ + 1) * k := one_le_mul_of_one_le_of_one_le spectrum_map_comp_3 from_membership
  have hr1 : r < 1 := by
    calc r = 1 * r := (one_mul r).symm
      _ ≤ (((c₁ : ℝ) + 2 * 3 ^ c₀ * c₁ + c₀ + 1) * k) * r := mul_le_mul_of_nonneg_right boolean_weight hr
      _ < 1 := h_det_norm_lower_bound
  have h_crk_lt_one : (c₁ : ℝ) * k * r < 1 := by
    have h_witness_76 : (c₁ : ℝ) ≤ (c₁ : ℝ) + 2 * 3 ^ c₀ * c₁ + c₀ + 1 := by
      have : (0 : ℝ) ≤ 2 * 3 ^ c₀ * c₁ := by positivity
      have : (0 : ℝ) ≤ c₀ := Nat.cast_nonneg _
      linarith
    calc (c₁ : ℝ) * k * r ≤ ((c₁ : ℝ) + 2 * 3 ^ c₀ * c₁ + c₀ + 1) * k * r :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_witness_76 h_k_pos.le) hr
      _ < 1 := h_det_norm_lower_bound
  have h_r_le_r_prime : r ^ 2 ≤ k * r := by
    calc r ^ 2 = r * r := sq r
      _ ≤ 1 * r := mul_le_mul_of_nonneg_right hr1.le hr
      _ ≤ k * r := mul_le_mul_of_nonneg_right from_membership hr
  have hrr1 : r ^ 2 ≤ r := by
    calc r ^ 2 = r * r := sq r
      _ ≤ 1 * r := mul_le_mul_of_nonneg_right hr1.le hr
      _ = r := one_mul r
  have hInv : structure_involution_properties D t y := ⟨hRA, h_norm_sq_nonneg, hy.2, h_dist⟩
  obtain ⟨d, -, -, β, χ, hch⟩ := hC D h_clearable_product t y hInv
  have h_q_in_omega_set : coercion_difference D y x ≤ r ^ 2 := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation.2
  have h_dist_uniform_avg : 0 ≤ coercion_difference D y x := quadratic_form_nonneg_matrix_determinant_diophantine_approximation_3 D h_dist _
  have hsym : coercion_difference D y x = coercion_difference D x y := ((k_div_r_nonneg D y h_dist).2.2.1 x x_eq_phi_zero).2.2.1
  have h_normal_form : (c₁ : ℝ) * coercion_difference D y x < 1 := by
    have e1 : (c₁ : ℝ) * coercion_difference D y x ≤ c₁ * r ^ 2 := mul_le_mul_of_nonneg_left h_q_in_omega_set (by positivity)
    have e2 := mul_le_mul_of_nonneg_left h_r_le_r_prime (by positivity : (0 : ℝ) ≤ c₁)
    linarith
  obtain ⟨a₀, ha₀, hxa⟩ := hch.surj_onto_image.2 x hx h_normal_form
  have h_embed_exists : χ 0 = y := hch.surj_onto_image.1
  have h_zero_in_ball : (0 : Fin d → ℂ) ∈ ball (0 : Fin d → ℂ) 1 := mem_ball_self one_pos
  have h_height_bound_30 := hch.pt 0 h_zero_in_ball
  have h_pt_image := hch.pt a₀ ha₀
  have norm_sq_bound_3 : ‖a₀‖ ^ 2 ≤ c₁ * coercion_difference D x y := by
    have := ((h_pt_image.2.2) 0 h_zero_in_ball).1
    rwa [sub_zero, hxa, h_embed_exists] at this
  have h_a0_norm_le : ‖a₀‖ ≤ c₁ * r := by
    have h2 : ‖a₀‖ ^ 2 ≤ ((c₁ : ℝ) * r) ^ 2 := by
      rw [← hsym] at norm_sq_bound_3
      calc ‖a₀‖ ^ 2 ≤ c₁ * coercion_difference D y x := norm_sq_bound_3
        _ ≤ c₁ * r ^ 2 := mul_le_mul_of_nonneg_left h_q_in_omega_set (by positivity)
        _ = 1 * (c₁ * r ^ 2) := (one_mul _).symm
        _ ≤ c₁ * (c₁ * r ^ 2) := mul_le_mul_of_nonneg_right h_c1_le_max (by positivity)
        _ = ((c₁ : ℝ) * r) ^ 2 := by ring
    calc ‖a₀‖ = √(‖a₀‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √(((c₁ : ℝ) * r) ^ 2) := Real.sqrt_le_sqrt h2
      _ = c₁ * r := Real.sqrt_sq (by positivity)
  have j_nonzero : ∀ x' ∈ D.X, D.twisted_determinant (proj_second_component D y) x' ≠ 0 := fun x' hx' => ((k_div_r_nonneg D y h_dist).2.2.1 x' hx').2.1
  have hg : 0 < matrix_entrywise_analytic_complex_structure_analytic_matrices.inner_product_of_Z_up D y := by
    show 0 < ‖D.twisted_determinant (proj_second_component D y) y‖
    exact norm_pos_iff.2 (j_nonzero y h_dist)
  obtain ⟨φ, h_phi_4, hφ⟩ := ((k_div_r_nonneg D y h_dist).1 f).1 hf
  obtain ⟨ψ, h_diff_on_ball, hψ⟩ := ((k_div_r_nonneg D y h_dist).1 (fun x' => D.twisted_determinant (proj_second_component D y) x')).1 (of_map_2 D (proj_second_component D y))
  set s : ℂ := ((√(matrix_entrywise_analytic_complex_structure_analytic_matrices.inner_product_of_Z_up D y ^ k) : ℝ) : ℂ) with hs
  set F : (Fin d → ℂ) → ℂ := fun b => φ (β b) * ψ (β b) ^ k / s with h_theta_zero_linear
  have h_f_eq_enreal : ∀ b ∈ ball (0 : Fin d → ℂ) 1, F b = f (χ b) * D.twisted_determinant (proj_second_component D y) (χ b) ^ k / s := by
    intro b hb
    have hpb := hch.pt b hb
    have b_bound_2 : χ b ∈ D.X := hpb.1.1
    rw [h_theta_zero_linear]
    simp only
    rw [← hpb.2.1, ← hφ _ b_bound_2, ← hψ _ b_bound_2]
  have hmaps : Set.MapsTo β (ball 0 1) (D.co y '' D.X) := fun b hb => ⟨χ b, (hch.pt b hb).1.1, (hch.pt b hb).2.1⟩
  have h_exists_f : DifferentiableOn ℂ F (ball 0 1) := by
    have h1 : DifferentiableOn ℂ (fun b => φ (β b)) (ball 0 1) := h_phi_4.comp β.differentiable.differentiableOn hmaps
    have h2 : DifferentiableOn ℂ (fun b => ψ (β b)) (ball 0 1) := h_diff_on_ball.comp β.differentiable.differentiableOn hmaps
    have h3 : DifferentiableOn ℂ (fun b => φ (β b) * ψ (β b) ^ k) (ball 0 1) := h1.mul (h2.pow k)
    rw [h_theta_zero_linear]
    simp only [div_eq_mul_inv]
    exact h3.mul_const s⁻¹
  have norm_origin_eq : ∀ b ∈ ball (0 : Fin d → ℂ) 1, p_adic_norm_formula D k f (χ b) = ‖F b‖ * √(t_pow_r_eq D (χ b) y ^ k) := by
    intro b hb
    rw [h_f_eq_enreal b hb]
    exact kernel_power_identity D k f (χ b) y (j_nonzero _ (hch.pt b hb).1.1) hg
  have h_one_le_k : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one h_k_pos]; exact from_membership
  have transition_matrix_existence : (0 : ℝ) < 1 / k := by positivity
  have h_norm_bound_4 : ∀ b ∈ ball (0 : Fin d → ℂ) (1 / k), ‖F b‖ ≤ 3 ^ c₀ := by
    intro b hb
    have hb1 : b ∈ ball (0 : Fin d → ℂ) 1 := ball_subset_ball h_one_le_k hb
    have hpb := hch.pt b hb1
    have b_bound_2 : χ b ∈ D.X := hpb.1.1
    have hnb : p_adic_norm_formula D k f (χ b) ≤ 1 := homogeneous_poly_eval_bound_galois_valuation_analytic_structure _ hpb.1
    have number_field_height_bound_main : ‖b‖ < 1 / k := by rwa [mem_ball, dist_zero_right] at hb
    have h_deriv_le : coercion_difference D y (χ b) ≤ 1 / k := by
      have h := (h_height_bound_30.2.2 b hb1).2
      rw [h_embed_exists, zero_sub, norm_neg] at h
      have h_eq_5 : ‖b‖ ≤ 1 := le_trans number_field_height_bound_main.le h_one_le_k
      calc coercion_difference D y (χ b) ≤ ‖b‖ ^ 2 := h
        _ = ‖b‖ * ‖b‖ := sq _
        _ ≤ ‖b‖ * 1 := mul_le_mul_of_nonneg_left h_eq_5 (norm_nonneg _)
        _ = ‖b‖ := mul_one _
        _ ≤ 1 / k := number_field_height_bound_main.le
    have h_deriv_nonneg : 0 ≤ coercion_difference D y (χ b) := quadratic_form_nonneg_matrix_determinant_diophantine_approximation_3 D h_dist _
    obtain ⟨h_delta_bound_3, -, h_pow_bound_5, -⟩ := hN D h_clearable_product (χ b) b_bound_2 y h_dist
    have hk' : 1 ≤ t_pow_r_eq D (χ b) y ^ k * (1 + 1 / (k : ℝ)) ^ (c₀ * k) := by
      calc (1 : ℝ) ≤ (t_pow_r_eq D (χ b) y * (1 + coercion_difference D y (χ b)) ^ c₀) ^ k := one_le_pow₀ h_pow_bound_5
        _ = t_pow_r_eq D (χ b) y ^ k * (1 + coercion_difference D y (χ b)) ^ (c₀ * k) := by rw [mul_pow, ← pow_mul]
        _ ≤ t_pow_r_eq D (χ b) y ^ k * (1 + 1 / (k : ℝ)) ^ (c₀ * k) := by gcongr
    have hE := one_plus_one_over_k_pow_bound c₀ k hk
    rw [norm_origin_eq b hb1] at hnb
    have pow_pos_term : 0 < t_pow_r_eq D (χ b) y ^ k := pow_pos h_delta_bound_3 k
    have hsq : ‖F b‖ ^ 2 * t_pow_r_eq D (χ b) y ^ k ≤ 1 := by
      have h := pow_le_one₀ (n := 2) (by positivity) hnb
      rwa [mul_pow, Real.sq_sqrt pow_pos_term.le] at h
    have h_log_height_nonneg_3 : (0 : ℝ) ≤ (1 + 1 / (k : ℝ)) ^ (c₀ * k) := by positivity
    have e1 := mul_le_mul_of_nonneg_left hk' (sq_nonneg ‖F b‖)
    have e2 := mul_le_mul_of_nonneg_right hsq h_log_height_nonneg_3
    have h_inter_prop : (3 : ℝ) ^ c₀ ≤ (3 ^ c₀ : ℝ) ^ 2 := le_self_pow₀ h3 two_ne_zero
    have zmod_two_2 : ‖F b‖ ^ 2 ≤ (3 ^ c₀ : ℝ) ^ 2 := by linarith
    calc ‖F b‖ = √(‖F b‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √((3 ^ c₀ : ℝ) ^ 2) := Real.sqrt_le_sqrt zmod_two_2
      _ = 3 ^ c₀ := Real.sqrt_sq (by positivity)
  have h_strict_fderiv : DifferentiableOn ℂ F (ball 0 (1 / k)) := h_exists_f.mono (ball_subset_ball h_one_le_k)
  have is_unit_preserved_under_ring_map : Set.MapsTo F (ball 0 (1 / k)) (closedBall (F 0) (2 * 3 ^ c₀)) := by
    intro b hb
    rw [mem_closedBall, dist_eq_norm]
    have h0 : (0 : Fin d → ℂ) ∈ ball (0 : Fin d → ℂ) (1 / k) := mem_ball_self transition_matrix_existence
    calc ‖F b - F 0‖ ≤ ‖F b‖ + ‖F 0‖ := norm_sub_le _ _
      _ ≤ 3 ^ c₀ + 3 ^ c₀ := add_le_add (h_norm_bound_4 b hb) (h_norm_bound_4 0 h0)
      _ = 2 * 3 ^ c₀ := by ring
  have h_in_ball : a₀ ∈ ball (0 : Fin d → ℂ) (1 / k) := by
    rw [mem_ball, dist_zero_right, lt_div_iff₀ h_k_pos]
    calc ‖a₀‖ * k ≤ c₁ * r * k := mul_le_mul_of_nonneg_right h_a0_norm_le h_k_pos.le
      _ = c₁ * k * r := by ring
      _ < 1 := h_crk_lt_one
  have dist_le_div_result := dist_le_div_mul_dist_of_mapsTo_ball h_strict_fderiv is_unit_preserved_under_ring_map h_in_ball
  rw [dist_zero_right, dist_eq_norm, div_div_eq_mul_div, div_one] at dist_le_div_result
  have hxv : p_adic_norm_formula D k f x = ‖F a₀‖ * √(t_pow_r_eq D x y ^ k) := by rw [← hxa]; exact norm_origin_eq a₀ ha₀
  have h_sc_t_pow_eq_one : t_pow_r_eq D y y = 1 := by
    show matrix_entrywise_analytic_complex_structure_analytic_matrices.inner_product_of_Z_up D y * matrix_entrywise_analytic_complex_structure_analytic_matrices.inner_product_of_Z_up D y / ‖D.twisted_determinant (proj_second_component D y) y‖ ^ 2 = 1
    have e : matrix_entrywise_analytic_complex_structure_analytic_matrices.inner_product_of_Z_up D y = ‖D.twisted_determinant (proj_second_component D y) y‖ := rfl
    rw [← e]; field_simp
  have hyv : p_adic_norm_formula D k f y = ‖F 0‖ := by
    rw [← h_embed_exists, norm_origin_eq 0 h_zero_in_ball, h_embed_exists, h_sc_t_pow_eq_one, one_pow, Real.sqrt_one, mul_one]
  obtain ⟨h_delta_bound_3, rho_cont_diff, h_pow_bound_5, -⟩ := hN D h_clearable_product x x_eq_phi_zero y h_dist
  have h_sc_t_pow_le_one : t_pow_r_eq D x y ≤ 1 := by
    have : 0 ≤ coercion_difference D y x / c₀ := div_nonneg h_dist_uniform_avg (Nat.cast_nonneg _)
    calc t_pow_r_eq D x y = t_pow_r_eq D x y * 1 := (mul_one _).symm
      _ ≤ t_pow_r_eq D x y * (1 + coercion_difference D y x / c₀) := mul_le_mul_of_nonneg_left (by linarith) h_delta_bound_3.le
      _ ≤ 1 := rho_cont_diff
  set P := √(t_pow_r_eq D x y ^ k) with hP
  have hu0 : 0 ≤ t_pow_r_eq D x y ^ k := pow_nonneg h_delta_bound_3.le k
  have hu1 : t_pow_r_eq D x y ^ k ≤ 1 := pow_le_one₀ h_delta_bound_3.le h_sc_t_pow_le_one
  have hP0 : 0 ≤ P := Real.sqrt_nonneg _
  have hP1 : P ≤ 1 := Real.sqrt_le_one.2 hu1
  have surj_witness_2 : t_pow_r_eq D x y ^ k ≤ P := by
    have := Real.mul_self_sqrt hu0
    rw [← hP] at this
    calc t_pow_r_eq D x y ^ k = P * P := this.symm
      _ ≤ P * 1 := mul_le_mul_of_nonneg_left hP1 hP0
      _ = P := mul_one P
  have diag_conjugator_low_eigenvalue : 1 / (1 + coercion_difference D y x) ^ (c₀ * k) ≤ t_pow_r_eq D x y ^ k := by
    have h1 : (1 : ℝ) ≤ t_pow_r_eq D x y ^ k * (1 + coercion_difference D y x) ^ (c₀ * k) := by
      calc (1 : ℝ) ≤ (t_pow_r_eq D x y * (1 + coercion_difference D y x) ^ c₀) ^ k := one_le_pow₀ h_pow_bound_5
        _ = t_pow_r_eq D x y ^ k * (1 + coercion_difference D y x) ^ (c₀ * k) := by rw [mul_pow, ← pow_mul]
    rw [div_le_iff₀ (by positivity)]
    exact h1
  have h_pow_bound_18 := bernoulli_inequality_reciprocal (c₀ * k) h_dist_uniform_avg
  push_cast at h_pow_bound_18
  have h1P : 1 - P ≤ c₀ * k * r := by
    have : (c₀ : ℝ) * k * coercion_difference D y x ≤ c₀ * k * r := by
      have : coercion_difference D y x ≤ r := le_trans h_q_in_omega_set hrr1
      exact mul_le_mul_of_nonneg_left this (by positivity)
    linarith
  have hF0 : ‖F 0‖ ≤ 1 := by rw [← hyv]; exact hny
  have h_norm_f_zero : 0 ≤ ‖F 0‖ := norm_nonneg _
  have hw := abs_norm_sub_norm_le (F a₀) (F 0)
  rw [abs_le] at hw
  rw [hxv, hyv]
  have hw0 : 0 ≤ ‖F a₀ - F 0‖ := norm_nonneg _
  have hfin : ‖F a₀ - F 0‖ ≤ 2 * 3 ^ c₀ * c₁ * k * r := by
    calc ‖F a₀ - F 0‖ ≤ 2 * 3 ^ c₀ * k * ‖a₀‖ := dist_le_div_result
      _ ≤ 2 * 3 ^ c₀ * k * (c₁ * r) := by gcongr
      _ = 2 * 3 ^ c₀ * c₁ * k * r := by ring
  have h_ker_finrank_eq : 0 ≤ (k : ℝ) * r := by positivity
  rw [abs_le]
  have h_nonneg_prod_5 : (0 : ℝ) ≤ c₁ * (k * r) := mul_nonneg (Nat.cast_nonneg _) h_ker_finrank_eq
  have h_nonneg_prod_3 : (0 : ℝ) ≤ c₀ * (k * r) := mul_nonneg (Nat.cast_nonneg _) h_ker_finrank_eq
  constructor
  · linarith [h_nonneg_prod_5, h_nonneg_prod_3, mul_nonneg (by linarith : (0:ℝ) ≤ 1 - ‖F 0‖) (by linarith : (0:ℝ) ≤ 1 - P), mul_nonneg (by linarith : (0:ℝ) ≤ ‖F a₀ - F 0‖ + (‖F a₀‖ - ‖F 0‖)) hP0,
      mul_nonneg h_norm_f_zero (by linarith : (0:ℝ) ≤ 1 - P), mul_nonneg hw0 (by linarith : (0:ℝ) ≤ 1 - P)]
  · linarith [h_nonneg_prod_5, h_nonneg_prod_3, mul_nonneg (by linarith : (0:ℝ) ≤ ‖F a₀ - F 0‖ - (‖F a₀‖ - ‖F 0‖)) hP0,
      mul_nonneg h_norm_f_zero (by linarith : (0:ℝ) ≤ 1 - P), mul_nonneg hw0 (by linarith : (0:ℝ) ≤ 1 - P)]

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation
