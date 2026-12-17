import Mathlib
import Proofs.bounded_homogeneous_matrix_bounds
import Proofs.symplectic_mobius_action
import Proofs.lie_cone_orbit_closure
import Proofs.lie_ideal_conjugation
import Proofs.lie_slice_complex_direction
import Proofs.symplectic_quadratic_bounds
import Proofs.matrix_coercion_multiplicative
import Proofs.homogeneous_norm_relation
import Proofs.phragmen_lindelof_bound
import Proofs.symmetric_norm_invariance
import Proofs.matrix_det_differentiability

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix Complex
variable {g : ℕ}

private lemma int_to_rat_mul (a b : matrix_over g ℤ) : omega_is_good (a * b) = omega_is_good a * omega_is_good b := by
  simp only [omega_is_good]
  exact Matrix.map_mul (f := Int.castRingHom ℚ)

private lemma ring_hom_one_matrix_quadratic_form_bounds_2 : omega_is_good (1 : matrix_over g ℤ) = 1 := by
  simp [omega_is_good]

private lemma action_composition_group_action_height_bounds_2 (a b : multiplicative_submultiplicative g) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) :
    multiplicative_action_instance (a * b).1 τ = multiplicative_action_instance a.1 (multiplicative_action_instance b.1 τ) := by
  obtain ⟨h1, h2, -, h4⟩ := helper_lemma g
  rw [h1, h1, h1, Submonoid.coe_mul, int_to_rat_mul]
  exact ((h4 _ (h2 b).1).2 τ hτ).2.2 _ (h2 a).1

private lemma group_action_preserves_subset (a : multiplicative_submultiplicative g) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) : multiplicative_action_instance a.1 τ ∈ symm_implies g := by
  obtain ⟨h1, h2, -, h4⟩ := helper_lemma g
  rw [h1]
  exact ((h4 _ (h2 a).1).2 τ hτ).1

private lemma gl_rep_one {τ : triplet_structure g} : multiplicative_action_instance (1 : multiplicative_submultiplicative g).1 τ = τ := by
  obtain ⟨h1, -, h3, -⟩ := helper_lemma g
  rw [h1, OneMemClass.coe_one, ring_hom_one_matrix_quadratic_form_bounds_2]
  exact (h3 τ).1

private lemma action_inverse_cancels_orbit_closure_filter (a : multiplicative_submultiplicative g) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) : multiplicative_action_instance a⁻¹.1 (multiplicative_action_instance a.1 τ) = τ := by
  rw [← action_composition_group_action_height_bounds_2 _ _ hτ, inv_mul_cancel, gl_rep_one]

private lemma group_action_left_inv (a : multiplicative_submultiplicative g) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) : multiplicative_action_instance a.1 (multiplicative_action_instance a⁻¹.1 τ) = τ := by
  rw [← action_composition_group_action_height_bounds_2 _ _ hτ, mul_inv_cancel, gl_rep_one]

private lemma action_continuous_on_matrix_quadratic_form_bounds (a : multiplicative_submultiplicative g) : ContinuousOn (multiplicative_action_instance a.1) (symm_implies g) := by
  obtain ⟨h1, h2, -, h4⟩ := helper_lemma g
  rw [show multiplicative_action_instance a.1 = mobius_transform_matrix_quadratic_form_bounds (omega_is_good a.1) from funext (h1 a.1)]
  exact (h4 _ (h2 a).1).1

private lemma w_function_additive_shift (σ : triplet_structure g) (S : Matrix (Fin g) (Fin g) ℝ) (z : ℂ)
    (B : Matrix (Fin g) (Fin g) ℤ) :
    sum_of_diagonal_imaginary_parts (σ + z • S.map ofReal + B.map (Int.cast : ℤ → ℂ)) = sum_of_diagonal_imaginary_parts σ + z.im * S.trace := by
  simp [sum_of_diagonal_imaginary_parts, Matrix.trace, Finset.sum_add_distrib, Finset.mul_sum]

private lemma exponential_decay_bound_matrix_quadratic_form_bounds {δ C₁ η t τS : ℝ} (m k : ℕ) (hδ : 0 < δ) (hC : δ ≤ C₁) (hη : 0 < η)
    (ht : Real.log (4 * (C₁ / δ) ^ (2 * (m + 1))) / (δ * η ^ 2) ≤ t) (hS : η * t ≤ τS) :
    C₁ ^ (2 * (m * (k + 1) + k)) * Real.exp (-(δ * (k + 1) * τS * η)) ≤
      δ ^ (2 * (m * (k + 1) + k)) / 4 := by
  set q := C₁ / δ with hq
  have integral_valued_implies_bounded_denominator : 1 ≤ q := by rw [hq, le_div_iff₀ hδ]; linarith
  set a := q ^ (2 * (m + 1)) with ha
  have imaginary_part_inequality : 1 ≤ a := one_le_pow₀ integral_valued_implies_bounded_denominator
  have hC₁ : C₁ = δ * q := by rw [hq]; field_simp
  have nonvanishing_log_representation : (k + 1 : ℝ) * Real.log (4 * a) ≤ δ * (k + 1) * τS * η := by
    have h1 : Real.log (4 * a) ≤ δ * η ^ 2 * t := by
      rw [div_le_iff₀ (by positivity)] at ht; linarith
    have h2 : δ * η ^ 2 * t ≤ δ * η * τS := by
      have := mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℝ) ≤ δ * η)
      nlinarith
    have h3 : (0 : ℝ) ≤ k + 1 := by positivity
    nlinarith
  have exp_nilpotent_intertiner : Real.exp (-(δ * (k + 1) * τS * η)) ≤ ((4 * a) ^ (k + 1))⁻¹ := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 4 * a), ← Real.exp_nat_mul, ← Real.exp_neg]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  have house_pow_le_pow_house : q ^ (2 * (m * (k + 1) + k)) ≤ a ^ (k + 1) := by
    rw [ha, ← pow_mul]
    exact pow_le_pow_right₀ integral_valued_implies_bounded_denominator (by nlinarith)
  rw [hC₁, mul_pow]
  have h_degree_bound_12 : 0 < δ ^ (2 * (m * (k + 1) + k)) := by positivity
  calc δ ^ (2 * (m * (k + 1) + k)) * q ^ (2 * (m * (k + 1) + k)) *
        Real.exp (-(δ * (k + 1) * τS * η))
      ≤ δ ^ (2 * (m * (k + 1) + k)) * a ^ (k + 1) * ((4 * a) ^ (k + 1))⁻¹ := by
        gcongr
    _ = δ ^ (2 * (m * (k + 1) + k)) * (1 / 4) ^ (k + 1) := by
        have : a ^ (k + 1) ≠ 0 := by positivity
        rw [mul_pow, one_div, inv_pow]
        field_simp
    _ ≤ δ ^ (2 * (m * (k + 1) + k)) * (1 / 4) :=
        mul_le_mul_of_nonneg_left (pow_le_of_le_one (by norm_num) (by norm_num) (by omega)) h_degree_bound_12.le
    _ = δ ^ (2 * (m * (k + 1) + k)) / 4 := by ring

private lemma diophantine_power_inequality {D X Y lift_to_Q close_to_one_condition auxiliary_structure_parametric_polynomial_construction_3 : ℝ} (m k : ℕ) (hD : 0 < D) (hu_prop : 0 ≤ lift_to_Q)
    (hN : close_to_one_condition ^ 2 = D * Y ^ 2) (hU : lift_to_Q ≤ auxiliary_structure_parametric_polynomial_construction_3 * close_to_one_condition ^ k) :
    (D ^ m * X ^ 2) ^ (k + 1) * lift_to_Q ^ 2 / D ^ (m * (k + 1) + k) ≤ (X ^ 2) ^ (k + 1) * auxiliary_structure_parametric_polynomial_construction_3 ^ 2 * (Y ^ 2) ^ k := by
  have threshold_bound_indexing_construction : lift_to_Q ^ 2 ≤ auxiliary_structure_parametric_polynomial_construction_3 ^ 2 * (D ^ k * (Y ^ 2) ^ k) := by
    calc lift_to_Q ^ 2 ≤ (auxiliary_structure_parametric_polynomial_construction_3 * close_to_one_condition ^ k) ^ 2 := pow_le_pow_left₀ hu_prop hU 2
      _ = auxiliary_structure_parametric_polynomial_construction_3 ^ 2 * (close_to_one_condition ^ 2) ^ k := by ring
      _ = auxiliary_structure_parametric_polynomial_construction_3 ^ 2 * (D ^ k * (Y ^ 2) ^ k) := by rw [hN, mul_pow]
  rw [div_le_iff₀ (by positivity)]
  calc (D ^ m * X ^ 2) ^ (k + 1) * lift_to_Q ^ 2 ≤ (D ^ m * X ^ 2) ^ (k + 1) * (auxiliary_structure_parametric_polynomial_construction_3 ^ 2 * (D ^ k * (Y ^ 2) ^ k)) :=
        mul_le_mul_of_nonneg_left threshold_bound_indexing_construction (by positivity)
    _ = (X ^ 2) ^ (k + 1) * auxiliary_structure_parametric_polynomial_construction_3 ^ 2 * (Y ^ 2) ^ k * D ^ (m * (k + 1) + k) := by ring

private lemma diophantine_quadratic_bound {D Y equivariant_function_weight close_to_one_condition s : ℝ} (n : ℕ) (hD : 0 < D) (hF : 0 ≤ equivariant_function_weight)
    (hN : close_to_one_condition ^ 2 = D * Y ^ 2) (h_norm_bound_4 : equivariant_function_weight ≤ s * close_to_one_condition ^ n) : equivariant_function_weight ^ 2 / D ^ n ≤ s ^ 2 * (Y ^ 2) ^ n := by
  rw [div_le_iff₀ (by positivity)]
  calc equivariant_function_weight ^ 2 ≤ (s * close_to_one_condition ^ n) ^ 2 := pow_le_pow_left₀ hF h_norm_bound_4 2
    _ = s ^ 2 * (close_to_one_condition ^ 2) ^ n := by ring
    _ = s ^ 2 * (Y ^ 2) ^ n * D ^ n := by rw [hN, mul_pow]; ring

private lemma bound_ratio_by_power {D Y equivariant_function_weight close_to_one_condition s δ : ℝ} (n : ℕ) (hD : 0 < D) (hN : close_to_one_condition ^ 2 = D * Y ^ 2)
    (hδ : 0 ≤ δ) (hY : δ ≤ Y) (hs : 0 ≤ s) (hF : 0 ≤ equivariant_function_weight) (norm_times_unit : 0 ≤ close_to_one_condition)
    (h : equivariant_function_weight ^ 2 / D ^ n ≤ s ^ 2 * (δ ^ (2 * n) / 4)) : equivariant_function_weight ≤ s / 2 * close_to_one_condition ^ n := by
  rw [div_le_iff₀ (by positivity)] at h
  have h1 : δ ^ (2 * n) ≤ (Y ^ 2) ^ n := by
    rw [pow_mul]; exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ hδ hY 2) n
  have h2 : equivariant_function_weight ^ 2 ≤ (s / 2 * close_to_one_condition ^ n) ^ 2 := by
    calc equivariant_function_weight ^ 2 ≤ s ^ 2 * (δ ^ (2 * n) / 4) * D ^ n := h
      _ ≤ s ^ 2 * ((Y ^ 2) ^ n / 4) * D ^ n := by gcongr
      _ = (s / 2) ^ 2 * (close_to_one_condition ^ 2) ^ n := by rw [hN, mul_pow]; ring
      _ = (s / 2 * close_to_one_condition ^ n) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ hF (by positivity) two_ne_zero).1 h2

private theorem main_estimate_transfer {M : ℕ} {c' η : ℝ} {𝒯 : Finset (Finset (separating_model_data g M))}
    (hB : Base g M c' 𝒯) (h7 : ∀ γ : multiplicative_submultiplicative g, ∀ τ ∈ symm_implies g,
      ‖rational_theta_series M (multiplicative_action_instance γ.1 τ)‖ ^ 2 = ‖(den γ.1 τ).det‖ * ‖rational_theta_series M τ‖ ^ 2)
    (hη : 0 < η) {T : Finset (separating_model_data g M)} (hT : T ∈ 𝒯) :
    ∃ R₀ : ℝ, ∀ (γ : multiplicative_submultiplicative g) (σ : triplet_structure g) (S : Matrix (Fin g) (Fin g) ℝ), R₀ ≤ sum_of_diagonal_imaginary_parts σ →
      η * sum_of_diagonal_imaginary_parts σ ≤ S.trace →
      (∀ z : ℂ, -η ≤ z.im → ∃ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm ∧
        hermite_reduction_conditions c' (σ + z • S.map ofReal + B.map (Int.cast : ℤ → ℂ))) →
      ∀ (k : ℕ) (u : triplet_structure g → ℂ) (s : ℝ), bounded_homogeneous_function_structure M k u → 0 ≤ s →
      (∀ z : ℂ, -η ≤ z.im →
        ‖Z_F_family M T (multiplicative_action_instance γ.1 (σ + z • S.map ofReal)) ^ (k + 1) * u (multiplicative_action_instance γ.1 (σ + z • S.map ofReal))‖ ≤
          s * ‖rational_theta_series M (multiplicative_action_instance γ.1 (σ + z • S.map ofReal))‖ ^ (4 ^ g * (k + 1) + k)) →
      ‖Z_F_family M T (multiplicative_action_instance γ.1 σ) ^ (k + 1) * u (multiplicative_action_instance γ.1 σ)‖ ≤
        s / 2 * ‖rational_theta_series M (multiplicative_action_instance γ.1 σ)‖ ^ (4 ^ g * (k + 1) + k) := by
  obtain ⟨C, δ, hδ, h_frobenius_defect_eq⟩ := hB.decay
  refine ⟨Real.log (4 * (max C δ / δ) ^ (2 * (4 ^ g + 1))) / (δ * η ^ 2), ?_⟩
  intro γ σ S hR hS ball_bounded_prop k u s hu hs homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  set C₁ := max C δ with hC₁
  have h_c1_nonneg : 0 < C₁ := hδ.trans_le (le_max_right _ _)
  obtain ⟨helper_first, h_helper_result_2, -, helper_result⟩ := helper_lemma g
  have hact : ∀ τ ∈ symm_implies g, multiplicative_action_instance γ.1 τ ∈ symm_implies g := by
    intro τ hτ; rw [helper_first]; exact ((helper_result _ (h_helper_result_2 γ).1).2 τ hτ).1
  obtain ⟨auxiliary_structure_parametric_polynomial_construction_3, h_unit_cofactor⟩ := hu.bdd
  set n := 4 ^ g * (k + 1) + k with hn
  set lam : ℝ := δ * (k + 1) * S.trace with is_homogeneous_2
  have h_well_defined : ∀ z : ℂ, -η ≤ z.im → σ + z • S.map ofReal ∈ symm_implies g := fun z hz => by
    obtain ⟨B, hBs, log_height_bound_10⟩ := ball_bounded_prop z hz
    exact (symmetric_shift_norm_invariance.symmetric_shift_preserves_set _ hBs).1 log_height_bound_10.1
  have moller_character_formula : ∀ z : ℂ, -η ≤ z.im → (den γ.1 (σ + z • S.map ofReal)).det ≠ 0 :=
    fun z hz => ((h_helper_result_2 γ).2 _ (h_well_defined z hz)).1
  obtain ⟨T', hT', h_eval_product⟩ := symmetric_shift_norm_invariance.exists_base_change_norm_identity hB hT γ
  have theta_diff_on : ∀ z : ℂ, -η ≤ z.im → ‖rational_theta_series M (σ + z • S.map ofReal)‖ ≤ C₁ := by
    intro z hz
    obtain ⟨B, hBs, log_height_bound_10⟩ := ball_bounded_prop z hz
    obtain ⟨_, _, hn'⟩ := symmetric_shift_norm_invariance.flat_val_translation_invariant main_finiteness_implies_coordinate_dependence_bound hB h7 hBs hT'
    rw [(hn' _ (h_well_defined z hz)).2]
    exact (pi_norm_le_iff_of_nonneg h_c1_nonneg.le).2 fun i => ((h_frobenius_defect_eq _ log_height_bound_10).2.1 i).trans (le_max_left _ _)
  have h_norm_bound_22 : ∀ z : ℂ, -η ≤ z.im → ‖Z_F_family M T' (σ + z • S.map ofReal)‖ ≤
      C₁ * Real.exp (-(δ * (sum_of_diagonal_imaginary_parts σ + z.im * S.trace))) := by
    intro z hz
    obtain ⟨B, hBs, log_height_bound_10⟩ := ball_bounded_prop z hz
    obtain ⟨T'', hT'', hn'⟩ := symmetric_shift_norm_invariance.flat_val_translation_invariant main_finiteness_implies_coordinate_dependence_bound hB h7 hBs hT'
    rw [(hn' _ (h_well_defined z hz)).1, ← w_function_additive_shift σ S z B]
    exact ((h_frobenius_defect_eq _ log_height_bound_10).2.2 T'' hT'').trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have h0 : σ + (0 : ℂ) • S.map ofReal = σ := by simp
  have h_cc_nonzero : -η ≤ (0 : ℂ).im := by simp; linarith
  have diag_conjugator_low_eigenvalue : δ ≤ ‖rational_theta_series M σ‖ := by
    obtain ⟨B, hBs, log_height_bound_10⟩ := ball_bounded_prop 0 h_cc_nonzero
    obtain ⟨_, _, hn'⟩ := symmetric_shift_norm_invariance.flat_val_translation_invariant main_finiteness_implies_coordinate_dependence_bound hB h7 hBs hT'
    rw [h0] at log_height_bound_10
    have hs0 := h_well_defined 0 h_cc_nonzero
    rw [h0] at hs0
    rw [(hn' σ hs0).2]
    obtain ⟨i, hi⟩ := (h_frobenius_defect_eq _ log_height_bound_10).1
    exact hi.trans (norm_le_pi_norm _ i)
  have hf : differentiable_on_matrix_subset (fun τ => Z_F_family M T τ ^ (k + 1) * u τ) :=
    matrix_differentiability.product_of_polynomials_is_polynomial (matrix_differentiability.power_of_polynomial_is_polynomial (matrix_differentiability.finite_set_preserves_property hB T) (k + 1))
      hu.jet_implies
  set Φ : ℂ → ℂ := fun z => (Z_F_family M T (multiplicative_action_instance γ.1 (σ + z • S.map ofReal)) ^ (k + 1) *
      u (multiplicative_action_instance γ.1 (σ + z • S.map ofReal))) ^ 2 / (den γ.1 (σ + z • S.map ofReal)).det ^ n *
      exp (-2 * I * lam * z) with hΦ
  have hdiff : ∀ z : ℂ, -(η / 2) ≤ z.im → DifferentiableAt ℂ Φ z := by
    intro z hz
    have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ w in nhds z, σ + w • S.map ofReal ∈ symm_implies g :=
      Filter.eventually_of_mem
        ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds (show -η < z.im by linarith))
        fun w hw => h_well_defined w (le_of_lt hw)
    have h1 := matrix_differentiability.composition_with_inverse_differentiable helper_lemma γ σ (S.map ofReal) hf homogeneous_form_eval_diophantine_approximation_main_2
    have h2 := matrix_differentiability.den_determinant_differentiable γ.1 σ (S.map ofReal) z
    exact ((h1.pow 2).div (h2.pow n) (pow_ne_zero _ (moller_character_formula z (by linarith)))).mul (by fun_prop)
  have hnorm : ∀ z : ℂ, ‖Φ z‖ = ‖Z_F_family M T (multiplicative_action_instance γ.1 (σ + z • S.map ofReal)) ^ (k + 1) *
      u (multiplicative_action_instance γ.1 (σ + z • S.map ofReal))‖ ^ 2 / ‖(den γ.1 (σ + z • S.map ofReal)).det‖ ^ n *
      Real.exp (2 * lam * z.im) := by
    intro z
    rw [hΦ, norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_exp]
    congr 2
    simp [Complex.mul_re, Complex.mul_im]
  have hsplit : ∀ z : ℂ, -η ≤ z.im →
      ‖Z_F_family M T (multiplicative_action_instance γ.1 (σ + z • S.map ofReal)) ^ (k + 1) * u (multiplicative_action_instance γ.1 (σ + z • S.map ofReal))‖ ^ 2 /
        ‖(den γ.1 (σ + z • S.map ofReal)).det‖ ^ n ≤
      (‖Z_F_family M T' (σ + z • S.map ofReal)‖ ^ 2) ^ (k + 1) * max auxiliary_structure_parametric_polynomial_construction_3 0 ^ 2 *
        (‖rational_theta_series M (σ + z • S.map ofReal)‖ ^ 2) ^ k := by
    intro z hz
    have hD : 0 < ‖(den γ.1 (σ + z • S.map ofReal)).det‖ := norm_pos_iff.2 (moller_character_formula z hz)
    have hU : ‖u (multiplicative_action_instance γ.1 (σ + z • S.map ofReal))‖ ≤
        max auxiliary_structure_parametric_polynomial_construction_3 0 * ‖rational_theta_series M (multiplicative_action_instance γ.1 (σ + z • S.map ofReal))‖ ^ k :=
      (h_unit_cofactor _ (hact _ (h_well_defined z hz))).trans
        (mul_le_mul_of_nonneg_right (le_max_left auxiliary_structure_parametric_polynomial_construction_3 0) (pow_nonneg (norm_nonneg _) _))
    have := diophantine_power_inequality (X := ‖Z_F_family M T' (σ + z • S.map ofReal)‖) (4 ^ g) k hD (norm_nonneg _)
      (h7 γ _ (h_well_defined z hz)) hU
    rw [← h_eval_product _ (h_well_defined z hz)] at this
    rw [norm_mul, norm_pow, show ∀ a b : ℝ, (a ^ (k + 1) * b) ^ 2 = (a ^ 2) ^ (k + 1) * b ^ 2 from
      fun a b => by ring]
    exact this
  have hA : ∀ z : ℂ, -(η / 2) ≤ z.im → ‖Φ z‖ ≤
      (C₁ ^ 2) ^ (k + 1) * Real.exp (-(2 * δ * (k + 1) * sum_of_diagonal_imaginary_parts σ)) * max auxiliary_structure_parametric_polynomial_construction_3 0 ^ 2 * (C₁ ^ 2) ^ k := by
    intro z hz
    have hz' : -η ≤ z.im := by linarith
    have hE : (Real.exp (-(δ * (sum_of_diagonal_imaginary_parts σ + z.im * S.trace))) ^ 2) ^ (k + 1) *
        Real.exp (2 * lam * z.im) = Real.exp (-(2 * δ * (k + 1) * sum_of_diagonal_imaginary_parts σ)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; rw [is_homogeneous_2]; push_cast; ring
    rw [hnorm]
    calc _ ≤ (‖Z_F_family M T' (σ + z • S.map ofReal)‖ ^ 2) ^ (k + 1) * max auxiliary_structure_parametric_polynomial_construction_3 0 ^ 2 *
          (‖rational_theta_series M (σ + z • S.map ofReal)‖ ^ 2) ^ k * Real.exp (2 * lam * z.im) :=
          mul_le_mul_of_nonneg_right (hsplit z hz') (Real.exp_pos _).le
      _ ≤ ((C₁ * Real.exp (-(δ * (sum_of_diagonal_imaginary_parts σ + z.im * S.trace)))) ^ 2) ^ (k + 1) * max auxiliary_structure_parametric_polynomial_construction_3 0 ^ 2 *
          (C₁ ^ 2) ^ k * Real.exp (2 * lam * z.im) := by
          have hX : (‖Z_F_family M T' (σ + z • S.map ofReal)‖ ^ 2) ^ (k + 1) ≤
              ((C₁ * Real.exp (-(δ * (sum_of_diagonal_imaginary_parts σ + z.im * S.trace)))) ^ 2) ^ (k + 1) :=
            pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (h_norm_bound_22 z hz') 2) _
          have hY : (‖rational_theta_series M (σ + z • S.map ofReal)‖ ^ 2) ^ k ≤ (C₁ ^ 2) ^ k :=
            pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (theta_diff_on z hz') 2) _
          refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hX (sq_nonneg _))
            hY (pow_nonneg (sq_nonneg _) _) (mul_nonneg (pow_nonneg (sq_nonneg _) _) (sq_nonneg _)))
            (Real.exp_pos _).le
      _ = (C₁ ^ 2) ^ (k + 1) * ((Real.exp (-(δ * (sum_of_diagonal_imaginary_parts σ + z.im * S.trace))) ^ 2) ^ (k + 1) *
          Real.exp (2 * lam * z.im)) * max auxiliary_structure_parametric_polynomial_construction_3 0 ^ 2 * (C₁ ^ 2) ^ k := by ring
      _ = (C₁ ^ 2) ^ (k + 1) * Real.exp (-(2 * δ * (k + 1) * sum_of_diagonal_imaginary_parts σ)) * max auxiliary_structure_parametric_polynomial_construction_3 0 ^ 2 *
          (C₁ ^ 2) ^ k := by rw [hE]
  have h_edge_surj : ∀ x : ℝ, ‖Φ ((x : ℂ) - ((η / 2 : ℝ) : ℂ) * I)‖ ≤
      s ^ 2 * C₁ ^ (2 * n) * Real.exp (-(lam * η)) := by
    intro x
    set z : ℂ := (x : ℂ) - ((η / 2 : ℝ) : ℂ) * I
    have hzi : z.im = -(η / 2) := by simp [z]
    have hz' : -η ≤ z.im := by rw [hzi]; linarith
    have hD : 0 < ‖(den γ.1 (σ + z • S.map ofReal)).det‖ := norm_pos_iff.2 (moller_character_formula z hz')
    have he := diophantine_quadratic_bound n hD (norm_nonneg _) (h7 γ _ (h_well_defined z hz')) (homogeneous_poly_eval_bound_galois_valuation_analytic_structure z hz')
    rw [hnorm, hzi, show 2 * lam * -(η / 2) = -(lam * η) by ring]
    refine mul_le_mul_of_nonneg_right (he.trans ?_) (Real.exp_pos _).le
    rw [pow_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (theta_diff_on z hz') 2) n) (sq_nonneg s)
  have hPL := phragmen_lindelof_estimate.phragmen_lindelof_boundary_bound (F := Φ) (by positivity) hdiff hA h_edge_surj
  rw [hnorm 0, h0] at hPL
  simp only [Complex.zero_im, mul_zero, Real.exp_zero, mul_one] at hPL
  have cl_plus_aj_bound := exponential_decay_bound_matrix_quadratic_form_bounds (4 ^ g) k hδ (le_max_right C δ) hη hR hS
  have hD0 : 0 < ‖(den γ.1 σ).det‖ := by
    have := moller_character_formula 0 h_cc_nonzero; rw [h0] at this; exact norm_pos_iff.2 this
  have hs0 := h_well_defined 0 h_cc_nonzero
  rw [h0] at hs0
  refine bound_ratio_by_power n hD0 (h7 γ σ hs0) hδ.le diag_conjugator_low_eigenvalue hs (norm_nonneg _) (norm_nonneg _) (hPL.trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by rw [is_homogeneous_2]; exact cl_plus_aj_bound) (sq_nonneg s)

theorem approximation_transfer_to_covering_holds : etale_subring_valuation := by
  intro g M 𝒯 hL 𝔩 τ₀ hN T hT
  obtain ⟨-, -, c, c', η, hc', hcc, hη, h_main_bound_2, intro_hypothesis_5, hB⟩ := id hL
  have hc : 0 < c := hc'.trans_le hcc
  obtain ⟨-, -, hfin, -, -, -, h7, -⟩ := index_type_option_holds g M 𝒯 hL
  set W := shifted_set 𝔩 τ₀ with hW
  have hWs : W ⊆ symm_implies g := fun τ hτ => hτ.1
  have h_finite_set_4 : (orbit_intersect_set W {τ | hermite_reduction_conditions c τ}).Finite := main_result_finite_level_set g c 𝔩 τ₀ hc hN
  have one_point_weighted_sum_probabilistic_independence_bounds : ∀ Z ∈ orbit_intersect_set W {τ | hermite_reduction_conditions c τ}, ∃ (coset_elem : Lie g) (τ' : triplet_structure g), compatible_tau_lie coset_elem τ' ∧ Z = shifted_set coset_elem τ' := by
    rintro Z ⟨⟨γ, rfl⟩, -⟩
    obtain ⟨helper_first, h_helper_result_2, -, -⟩ := helper_lemma g
    obtain ⟨h_last_hyp_3, -, symplectic_preserves_slices⟩ := symplectic_group_preserves_slices g (omega_is_good γ.1) (h_helper_result_2 γ).1
    obtain ⟨coset_elem, h_witness_55⟩ := h_last_hyp_3 𝔩
    obtain ⟨h_dom, -, -, h_zero_locus_prop, -⟩ := (symplectic_preserves_slices 𝔩 coset_elem h_witness_55).2.2 τ₀ hN.1
    refine ⟨coset_elem, _, h_dom hN, ?_⟩
    rw [show multiplicative_action_instance γ.1 = mobius_transform_matrix_quadratic_form_bounds (omega_is_good γ.1) from funext (helper_first γ.1), h_zero_locus_prop]
  choose! h_morph_eval h_eval_choice nonvanishing_period h_diag_decomposition using one_point_weighted_sum_probabilistic_independence_bounds
  choose elementary_transform_set h_mem_span_4 using fun Z : Set (triplet_structure g) => intro_hypothesis_5 (real_span_lie (h_morph_eval Z)) (cast_to_complex (h_eval_choice Z))
  obtain ⟨R₁, hR₁⟩ := (h_finite_set_4.image elementary_transform_set).bddAbove
  obtain ⟨R₀, hR₀⟩ := main_estimate_transfer hB h7 hη hT
  set R := max R₀ R₁
  set power_bound_property := {τ : triplet_structure g | hermite_reduction_conditions c τ ∧ sum_of_diagonal_imaginary_parts τ ≤ R}
  have hKc : IsCompact power_bound_property := (main_finiteness_implies_coordinate_dependence_bound g).2.2.1 c R hc
  have proper_subgroup_bound : ∀ Z ∈ orbit_intersect_set W {τ | hermite_reduction_conditions c τ}, IsCompact (Z ∩ power_bound_property) := by
    intro Z one_point_weighted_sum_probabilistic_independence_bounds
    refine hKc.of_isClosed_subset (isClosed_of_closure_subset fun x hx => ?_) Set.inter_subset_right
    have hxK : x ∈ power_bound_property := hKc.isClosed.closure_subset (closure_mono Set.inter_subset_right hx)
    refine ⟨?_, hxK⟩
    have hx' := closure_mono Set.inter_subset_left hx
    rw [h_diag_decomposition Z one_point_weighted_sum_probabilistic_independence_bounds] at hx' ⊢
    exact (slice_set_lattice_properties_result g _ _ (nonvanishing_period Z one_point_weighted_sum_probabilistic_independence_bounds)).2.2.1 x hxK.1.1 hx'
  have : Finite (multiplicative_submultiplicative g ⧸ lift_matrix_invariance g M) := Subgroup.finite_quotient_of_finiteIndex
  have approx_z_exists : ∀ (Z : Set (triplet_structure g)) (q : multiplicative_submultiplicative g ⧸ lift_matrix_invariance g M), ∃ x : multiplicative_submultiplicative g,
      (∃ y : multiplicative_submultiplicative g, multiplicative_action_instance y.1 '' W = Z ∧ (y : multiplicative_submultiplicative g ⧸ lift_matrix_invariance g M) = q) →
        multiplicative_action_instance x.1 '' W = Z ∧ (x : multiplicative_submultiplicative g ⧸ lift_matrix_invariance g M) = q := by
    intro Z q
    by_cases h : ∃ y : multiplicative_submultiplicative g, multiplicative_action_instance y.1 '' W = Z ∧ (y : multiplicative_submultiplicative g ⧸ lift_matrix_invariance g M) = q
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose pick approx_z_exists using approx_z_exists
  set Q := fun Z : Set (triplet_structure g) => {q : multiplicative_submultiplicative g ⧸ lift_matrix_invariance g M | ∃ y : multiplicative_submultiplicative g, multiplicative_action_instance y.1 '' W = Z ∧ (y : multiplicative_submultiplicative g ⧸ lift_matrix_invariance g M) = q}
  refine ⟨⋃ Z ∈ orbit_intersect_set W {τ | hermite_reduction_conditions c τ}, ⋃ q ∈ Q Z, multiplicative_action_instance (pick Z q)⁻¹.1 '' (Z ∩ power_bound_property), ?_, ?_, ?_⟩
  · intro x hx
    simp only [Set.mem_iUnion, Set.mem_image] at hx
    obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds, q, hq, y, ⟨poly_arg_vanishes, -⟩, rfl⟩ := hx
    rw [← (approx_z_exists Z q hq).1] at poly_arg_vanishes
    obtain ⟨w, hw, rfl⟩ := poly_arg_vanishes
    rw [action_inverse_cancels_orbit_closure_filter _ (hWs hw)]
    exact hw
  · exact h_finite_set_4.isCompact_biUnion fun Z one_point_weighted_sum_probabilistic_independence_bounds => (Set.toFinite (Q Z)).isCompact_biUnion fun q _ =>
      (proper_subgroup_bound Z one_point_weighted_sum_probabilistic_independence_bounds).image_of_continuousOn ((action_continuous_on_matrix_quadratic_form_bounds _).mono fun x hx => hx.2.1.1)
  intro k u s hu hs hbound τ hτ
  obtain ⟨γ, hγ⟩ := h_main_bound_2 τ hτ.1
  have z_in_weight_le_submodule : multiplicative_action_instance γ.1 '' W ∈ orbit_intersect_set W {τ | hermite_reduction_conditions c τ} := ⟨⟨γ, rfl⟩, ⟨_, ⟨τ, hτ, rfl⟩, hγ⟩⟩
  by_cases hR : R ≤ sum_of_diagonal_imaginary_parts (multiplicative_action_instance γ.1 τ)
  · right
    set Z := multiplicative_action_instance γ.1 '' W
    have h_coset_mem : multiplicative_action_instance γ.1 τ ∈ shifted_set (h_morph_eval Z) (h_eval_choice Z) := h_diag_decomposition Z z_in_weight_le_submodule ▸ ⟨τ, hτ, rfl⟩
    obtain ⟨S, hSU, h_transcendental, ball_bounded_prop⟩ := h_mem_span_4 Z (multiplicative_action_instance γ.1 τ) hγ h_coset_mem.2
      ((hR₁ ⟨Z, z_in_weight_le_submodule, rfl⟩).trans ((le_max_right _ _).trans hR))
    have galois_gl_finite_fiber_4 := (slice_set_lattice_properties_result g _ _ (nonvanishing_period Z z_in_weight_le_submodule)).2.1 _ h_coset_mem
    have key := hR₀ γ⁻¹ (multiplicative_action_instance γ.1 τ) S ((le_max_left _ _).trans hR) h_transcendental ball_bounded_prop k u s hu hs ?_
    · rwa [action_inverse_cancels_orbit_closure_filter _ hτ.1] at key
    intro z hz
    obtain ⟨B, hBs, log_height_bound_10⟩ := ball_bounded_prop z hz
    have hmem : multiplicative_action_instance γ.1 τ + z • S.map ofReal ∈ symm_implies g :=
      (symmetric_shift_norm_invariance.symmetric_shift_preserves_set _ hBs).mp log_height_bound_10.1
    have hws := main_result_complex_direction_in_slice g _ _ S galois_gl_finite_fiber_4.1 hSU z hmem
    rw [galois_gl_finite_fiber_4.2.1, ← h_diag_decomposition Z z_in_weight_le_submodule] at hws
    obtain ⟨w, hw, hw'⟩ := hws
    rw [← hw', action_inverse_cancels_orbit_closure_filter _ (hWs hw)]
    exact hbound w hw
  · left
    obtain ⟨h_is_integral_18, hxq⟩ := approx_z_exists (multiplicative_action_instance γ.1 '' W) γ ⟨γ, rfl, rfl⟩
    have hst : (pick (multiplicative_action_instance γ.1 '' W) γ)⁻¹ * γ ∈ lift_matrix_invariance g M := QuotientGroup.eq.mp hxq
    refine ⟨γ⁻¹ * pick (multiplicative_action_instance γ.1 '' W) γ, ?_, multiplicative_action_instance (pick (multiplicative_action_instance γ.1 '' W) γ)⁻¹.1 (multiplicative_action_instance γ.1 τ), ?_, ?_⟩
    · simpa using inv_mem hst
    · simp only [Set.mem_iUnion, Set.mem_image]
      exact ⟨_, z_in_weight_le_submodule, γ, ⟨γ, rfl, rfl⟩, multiplicative_action_instance γ.1 τ, ⟨⟨τ, hτ, rfl⟩, hγ, le_of_not_ge hR⟩, rfl⟩
    · rw [action_composition_group_action_height_bounds_2 _ _ (group_action_preserves_subset _ (group_action_preserves_subset _ hτ.1)), group_action_left_inv _ (group_action_preserves_subset _ hτ.1),
        action_inverse_cancels_orbit_closure_filter _ hτ.1]

end matrix_quadratic_form_bounds
