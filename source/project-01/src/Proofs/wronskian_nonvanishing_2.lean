import Mathlib
import Proofs.weighted_polynomial_differentiable

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.A.abc_exponential_polynomial

open Complex Metric

theorem analytic_approximation_bound_abc_exponential_polynomial {N δ : ℕ} (g : Fin N → ℂ → ℂ) (hg : ∀ j, DifferentiableOn ℂ (g j) (ball 0 1))
    (K : ℕ) (K0 : ℝ) (hK0 : 1 ≤ K0)
    (hS : ∀ c : Fin N → ℂ,
      ((∀ l ≤ K, complex_adjoint_map l (fun q => ∑ j, c j * g j q) 0 = 0) →
          ∀ q ∈ ball (0 : ℂ) 1, ∑ j, c j * g j q = 0) ∧
      ∀ M : ℝ, 0 ≤ M → (∀ l ≤ K, ‖complex_adjoint_map l (fun q => ∑ j, c j * g j q) 0‖ ≤ M) →
        ∀ q : ℂ, ‖q‖ ≤ 1 / 4 →
          ‖(∑ j, c j * g j q) -
              ∑ k ∈ Finset.range (K + 1), complex_adjoint_map k (fun q => ∑ j, c j * g j q) 0 * q ^ k‖ ≤
            2 * (K0 * M) * (2 * ‖q‖) ^ (K + 1))
    (μ1 : ℕ) (h_kappa_witness : ℝ)
    (hB : ∀ v : Fin ((δ + 1) * (K + 1)) → ℂ, ∀ ζ ∈ ({0} : Set ℂ),
      (v ≠ 0 → rank_bound_inequality μ1 h_kappa_witness (1 / 4) (fun u => ∑ j, v j * monomial_power_basis δ K j u) ζ) ∧
        ∃ l ≤ μ1, ‖v‖ ≤ h_kappa_witness * ‖complex_adjoint_map l (fun u => ∑ j, v j * monomial_power_basis δ K j u) ζ‖)
    (w : Fin (δ + 1) → Fin N → ℂ) (hw : ∃ u ∈ upper_half_plane_abc_analytic_foundation, weighted_polynomial_sum_abc_approximation_bounds g w u ≠ 0)
    (ζ : ℂ) (hζ : 3 / 4 ≤ ζ.im)
    (integral_valued_implies_bounded_denominator : Real.exp 2 * ‖e_anticommutation ζ‖ ≤ 1 / 4)
    (norm_inv_two_rat_le_one : (δ + 1) * (2 * K0 * (2 * Real.exp 2) ^ (K + 1)) * ‖e_anticommutation ζ‖ * |h_kappa_witness| * 4 ^ μ1 ≤ 1 / 2) :
    rank_bound_inequality μ1 (2 * h_kappa_witness + 1) (1 / 4) (weighted_polynomial_sum_abc_approximation_bounds g w) ζ := by
  obtain ⟨w', hw'⟩ := reindex_weighted_sum_as_power_series g w ζ
  set q0 := e_anticommutation ζ with zero_character_bounded_denominator
  set Q := Real.exp 2 with hQ
  set C1 : ℝ := (δ + 1) * (2 * K0 * (2 * Q) ^ (K + 1)) with spectrum_map_comp_4
  have q0_ne_zero : q0 ≠ 0 := Complex.exp_ne_zero _
  have h_q0_norm_pos : 0 < ‖q0‖ := norm_pos_iff.2 q0_ne_zero
  have h_q_plus_one_bound : 1 ≤ Q := Real.one_le_exp (by norm_num)
  have h_q0_norm_le_one : ‖q0‖ ≤ 1 := by nlinarith
  have h_k0_nonneg : 0 ≤ K0 := by linarith
  have h_nonneg_8 : 0 ≤ C1 := mul_nonneg (by positivity) (mul_nonneg (mul_nonneg zero_le_two h_k0_nonneg)
    (by positivity))
  set x' : Fin ((δ + 1) * (K + 1)) → ℂ := fun i =>
    complex_adjoint_map ((finProdFinEquiv.symm i).2 : ℕ) (weighted_sum_evaluation g w' (finProdFinEquiv.symm i).1) 0 with hx'
  set x : Fin ((δ + 1) * (K + 1)) → ℂ := fun i => x' i * q0 ^ ((finProdFinEquiv.symm i).2 : ℕ)
    with hx
  set H : ℂ → ℂ := fun v => weighted_polynomial_sum_abc_approximation_bounds g w (ζ + v) with hH
  set E : ℂ → ℂ := fun v => ∑ i, x i * monomial_power_basis δ K i v with hE
  set M := ‖x'‖ with hM
  have h_eval_eq_zero : M * ‖q0‖ ^ K ≤ ‖x‖ := by
    have hp : 0 < ‖q0‖ ^ K := pow_pos h_q0_norm_pos K
    have h : M ≤ ‖x‖ / ‖q0‖ ^ K := by
      refine (pi_norm_le_iff_of_nonneg (div_nonneg (norm_nonneg _) hp.le)).2 (fun i => ?_)
      rw [le_div_iff₀ hp]
      calc ‖x' i‖ * ‖q0‖ ^ K ≤ ‖x' i‖ * ‖q0‖ ^ ((finProdFinEquiv.symm i).2 : ℕ) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) h_q0_norm_le_one
              (Fin.is_le _)) (norm_nonneg _)
        _ = ‖x i‖ := by simp only [x, norm_mul, norm_pow]
        _ ≤ ‖x‖ := norm_le_pi_norm x i
    rwa [le_div_iff₀ hp] at h
  have h_deg : ∀ j : Fin (δ + 1), ∀ l ≤ K, ‖complex_adjoint_map l (fun q => ∑ k, w' j k * g k q) 0‖ ≤ M := by
    intro j l hl
    have h := norm_le_pi_norm x' (finProdFinEquiv (j, ⟨l, by omega⟩))
    simp only [x', Equiv.symm_apply_apply] at h
    exact h
  have coord_ne_zero : x ≠ 0 := by
    intro hx0
    obtain ⟨u, hu, hfu⟩ := hw
    apply hfu
    have h_z_eval : ∀ j, ∀ q ∈ ball (0 : ℂ) 1, ∑ k, w' j k * g k q = 0 := by
      intro j
      refine (hS (w' j)).1 (fun l hl => ?_)
      have h := congrFun hx0 (finProdFinEquiv (j, ⟨l, by omega⟩))
      simp only [x, x', Pi.zero_apply, Equiv.symm_apply_apply] at h
      rcases mul_eq_zero.1 h with h | h
      · exact h
      · exact absurd h (pow_ne_zero _ q0_ne_zero)
    have hu2 : ζ + (u - ζ) = u := by ring
    have h := hw' (u - ζ)
    rw [hu2] at h
    rw [h]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    have hmem : q0 * e_anticommutation (u - ζ) ∈ ball (0 : ℂ) 1 := by
      rw [zero_character_bounded_denominator, ← add_mul_single_index_vector_analyticity, hu2]
      exact mobius_in_unit_ball hu
    simp only [weighted_sum_evaluation]
    rw [h_z_eval j _ hmem, mul_zero]
  obtain ⟨h_exp_bound, sum_type_cardinality_bound, path_extension_with_constraints, hxb⟩ := hB x 0 rfl
  obtain ⟨h_kappa_ge_one, -, l1, l_ne_one, -, h_last_22⟩ := h_exp_bound coord_ne_zero
  have h_diff_on_ball_6 : DifferentiableOn ℂ H (ball 0 (1 / 2)) :=
    (differentiable_on_composed_polynomial_weight g hg w).comp (s := ball 0 (1 / 2)) (f := fun v => ζ + v) (by fun_prop)
      (fun v ratio_le_sum_cross => shift_into hζ ratio_le_sum_cross)
  have disc_formula : Differentiable ℂ E := by
    simp only [E, monomial_power_basis, e_anticommutation]
    fun_prop
  have hT : ∀ t ∈ closedBall (0 : ℂ) (1 / 4), ‖H t - E t‖ ≤ C1 * ‖q0‖ * ‖x‖ := by
    intro t ht
    have ht' : ‖t‖ ≤ 1 / 4 := by simpa using ht
    have hee : ‖e_anticommutation t‖ ≤ Q := by
      rw [abc_analytic_foundation.q_param_norm_formula]
      apply Real.exp_le_exp.2
      have h1 := abs_le.1 (Complex.abs_im_le_norm t)
      have hpi := Real.pi_pos
      have pi_le_four_2 := Real.pi_le_four
      nlinarith
    have hq : ‖q0 * e_anticommutation t‖ ≤ Q * ‖q0‖ := by
      rw [norm_mul]
      nlinarith [norm_nonneg q0, norm_nonneg (e_anticommutation t)]
    have hq4 : ‖q0 * e_anticommutation t‖ ≤ 1 / 4 := by linarith
    have jacobian_nondegenerate : E t = ∑ j : Fin (δ + 1), t ^ (j : ℕ) * ∑ k ∈ Finset.range (K + 1),
        complex_adjoint_map k (fun q => ∑ k', w' j k' * g k' q) 0 * (q0 * e_anticommutation t) ^ k := by
      simp only [E, monomial_power_basis_sum_decomposition]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [← Fin.sum_univ_eq_sum_range (fun k => complex_adjoint_map k (fun q => ∑ k', w' j k' * g k' q) 0 *
        (q0 * e_anticommutation t) ^ k) (K + 1)]
      congr 1
      refine Finset.sum_congr rfl (fun k _ => ?_)
      simp only [x, x', Equiv.symm_apply_apply, mul_pow]
      rw [show weighted_sum_evaluation g w' j = fun q => ∑ k', w' j k' * g k' q from rfl]
      ring
    have h_def_eq : H t = ∑ j : Fin (δ + 1), t ^ (j : ℕ) * ∑ k', w' j k' * g k' (q0 * e_anticommutation t) := by
      simp only [H]
      rw [hw' t]
      rfl
    rw [h_def_eq, jacobian_nondegenerate, ← Finset.sum_sub_distrib]
    have hj : ∀ j : Fin (δ + 1), ‖t ^ (j : ℕ) * ∑ k', w' j k' * g k' (q0 * e_anticommutation t) -
        t ^ (j : ℕ) * ∑ k ∈ Finset.range (K + 1),
          complex_adjoint_map k (fun q => ∑ k', w' j k' * g k' q) 0 * (q0 * e_anticommutation t) ^ k‖ ≤
        2 * (K0 * M) * (2 * (Q * ‖q0‖)) ^ (K + 1) := by
      intro j
      rw [← mul_sub, norm_mul, norm_pow]
      have h1 : ‖t‖ ^ (j : ℕ) ≤ 1 := pow_le_one₀ (norm_nonneg _) (by linarith)
      have hr := (hS (w' j)).2 M (norm_nonneg _) (h_deg j) (q0 * e_anticommutation t) hq4
      have hKM : 0 ≤ 2 * (K0 * M) := mul_nonneg zero_le_two (mul_nonneg h_k0_nonneg (norm_nonneg _))
      calc ‖t‖ ^ (j : ℕ) * ‖∑ k', w' j k' * g k' (q0 * e_anticommutation t) - ∑ k ∈ Finset.range (K + 1),
            complex_adjoint_map k (fun q => ∑ k', w' j k' * g k' q) 0 * (q0 * e_anticommutation t) ^ k‖
          ≤ 1 * (2 * (K0 * M) * (2 * ‖q0 * e_anticommutation t‖) ^ (K + 1)) :=
            mul_le_mul h1 hr (norm_nonneg _) zero_le_one
        _ ≤ 2 * (K0 * M) * (2 * (Q * ‖q0‖)) ^ (K + 1) := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) (by linarith) _) hKM
    calc _ ≤ ∑ j : Fin (δ + 1), 2 * (K0 * M) * (2 * (Q * ‖q0‖)) ^ (K + 1) :=
          le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun j _ => hj j))
      _ = C1 * ‖q0‖ * (M * ‖q0‖ ^ K) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, spectrum_map_comp_4]
          push_cast
          ring
      _ ≤ C1 * ‖q0‖ * ‖x‖ := mul_le_mul_of_nonneg_left h_eval_eq_zero (mul_nonneg h_nonneg_8 (norm_nonneg _))
  have h_poly_ideal : DifferentiableOn ℂ (fun v => H v - E v) (ball 0 (1 / 2)) :=
    h_diff_on_ball_6.sub disc_formula.differentiableOn
  have hsplit : ∀ l, complex_adjoint_map l H 0 = complex_adjoint_map l E 0 + complex_adjoint_map l (fun v => H v - E v) 0 := by
    intro l
    calc complex_adjoint_map l H 0 = complex_adjoint_map l (fun v => E v + (H v - E v)) 0 := by
          congr 1
          funext v
          ring
      _ = _ := derivative_additivity_abc_exponential_polynomial isOpen_ball (mem_ball_self (by norm_num)) disc_formula.differentiableOn h_poly_ideal l
  set τ := C1 * ‖q0‖ * ‖x‖ with hτ
  have h_continuous_6 : ∀ l, ‖complex_adjoint_map l (fun v => H v - E v) 0‖ * (1 / 4) ^ l ≤ τ := by
    intro l
    refine abc_analytic_foundation.A.taylor_coefficient_bound_alias _ 0 (1 / 4) _ (by norm_num) ?_ hT l
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by norm_num)]
    exact h_poly_ideal.mono (closedBall_subset_ball (by norm_num))
  obtain ⟨val_le_sup, hls, hmax⟩ := Finset.exists_max_image (Finset.range (μ1 + 1))
    (fun l => ‖complex_adjoint_map l H 0‖ * (1 / 4 : ℝ) ^ l) ⟨0, by simp⟩
  set m := ‖complex_adjoint_map val_le_sup H 0‖ * (1 / 4 : ℝ) ^ val_le_sup with hm
  have h_applied_3 : ∀ l ≤ μ1, ‖complex_adjoint_map l E 0‖ * (1 / 4 : ℝ) ^ l ≤ m + τ := by
    intro l hl
    have h1 : complex_adjoint_map l E 0 = complex_adjoint_map l H 0 - complex_adjoint_map l (fun v => H v - E v) 0 := by
      rw [hsplit l]
      ring
    rw [h1]
    have hp : 0 ≤ (1 / 4 : ℝ) ^ l := by positivity
    calc ‖complex_adjoint_map l H 0 - complex_adjoint_map l (fun v => H v - E v) 0‖ * (1 / 4) ^ l
        ≤ (‖complex_adjoint_map l H 0‖ + ‖complex_adjoint_map l (fun v => H v - E v) 0‖) * (1 / 4) ^ l :=
          mul_le_mul_of_nonneg_right (norm_sub_le _ _) hp
      _ = ‖complex_adjoint_map l H 0‖ * (1 / 4) ^ l + ‖complex_adjoint_map l (fun v => H v - E v) 0‖ * (1 / 4) ^ l := by ring
      _ ≤ m + τ := add_le_add (hmax l (Finset.mem_range.2 (by omega))) (h_continuous_6 l)
  have hmt : 0 ≤ m + τ := le_trans (by positivity) (h_applied_3 0 (Nat.zero_le _))
  have hx2 : ‖x‖ ≤ h_kappa_witness * 4 ^ μ1 * (m + τ) := by
    have h4 : ‖complex_adjoint_map sum_type_cardinality_bound E 0‖ ≤ (m + τ) * 4 ^ μ1 := by
      have ha := h_applied_3 sum_type_cardinality_bound path_extension_with_constraints
      have house_pow_le_pow_house : (4 : ℝ) ^ sum_type_cardinality_bound ≤ 4 ^ μ1 := pow_le_pow_right₀ (by norm_num) path_extension_with_constraints
      calc ‖complex_adjoint_map sum_type_cardinality_bound E 0‖ = ‖complex_adjoint_map sum_type_cardinality_bound E 0‖ * (1 / 4 : ℝ) ^ sum_type_cardinality_bound * 4 ^ sum_type_cardinality_bound := by
            rw [mul_assoc, ← mul_pow]
            norm_num
        _ ≤ (m + τ) * 4 ^ sum_type_cardinality_bound := mul_le_mul_of_nonneg_right ha (by positivity)
        _ ≤ (m + τ) * 4 ^ μ1 := mul_le_mul_of_nonneg_left house_pow_le_pow_house hmt
    calc ‖x‖ ≤ h_kappa_witness * ‖complex_adjoint_map sum_type_cardinality_bound E 0‖ := hxb
      _ ≤ h_kappa_witness * ((m + τ) * 4 ^ μ1) := mul_le_mul_of_nonneg_left h4 (by linarith)
      _ = h_kappa_witness * 4 ^ μ1 * (m + τ) := by ring
  have result_component : τ ≤ m := by
    have h1 : τ ≤ C1 * ‖q0‖ * (h_kappa_witness * 4 ^ μ1 * (m + τ)) :=
      mul_le_mul_of_nonneg_left hx2 (mul_nonneg h_nonneg_8 (norm_nonneg _))
    rw [abs_of_pos (by linarith : (0 : ℝ) < h_kappa_witness)] at norm_inv_two_rat_le_one
    have h3 : (C1 * ‖q0‖ * h_kappa_witness * 4 ^ μ1) * (m + τ) ≤ 1 / 2 * (m + τ) :=
      mul_le_mul_of_nonneg_right norm_inv_two_rat_le_one hmt
    have h2 : C1 * ‖q0‖ * (h_kappa_witness * 4 ^ μ1 * (m + τ)) = (C1 * ‖q0‖ * h_kappa_witness * 4 ^ μ1) * (m + τ) := by ring
    linarith
  have floor_log_pos : 0 < m := by
    by_contra hle
    have hle' : m ≤ 0 := not_lt.1 hle
    have hx0 : ‖x‖ ≤ 0 := le_trans hx2 (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by linarith) (by positivity)) (by linarith))
    exact coord_ne_zero (norm_le_zero_iff.1 hx0)
  have kernel_nonzero : complex_adjoint_map val_le_sup H 0 ≠ 0 := by
    intro h0
    rw [hm, h0, norm_zero, zero_mul] at floor_log_pos
    exact lt_irrefl _ floor_log_pos
  have rank_bound_inequality_2 : rank_bound_inequality μ1 (2 * h_kappa_witness + 1) (1 / 4) H 0 := by
    refine ⟨by linarith, ?_, val_le_sup, by simpa [Nat.lt_succ_iff] using hls, kernel_nonzero, fun t ht => ?_⟩
    · rw [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num]
      exact h_diff_on_ball_6
    · have jacobian_nondegenerate : ‖E t‖ ≤ h_kappa_witness * (m + τ) := by
        calc ‖E t‖ ≤ h_kappa_witness * ‖complex_adjoint_map l1 E 0‖ * (1 / 4) ^ l1 := h_last_22 t ht
          _ = h_kappa_witness * (‖complex_adjoint_map l1 E 0‖ * (1 / 4) ^ l1) := by ring
          _ ≤ h_kappa_witness * (m + τ) := mul_le_mul_of_nonneg_left (h_applied_3 l1 l_ne_one) (by linarith)
      have hsum : ‖H t‖ ≤ ‖E t‖ + ‖H t - E t‖ := by
        calc ‖H t‖ = ‖E t + (H t - E t)‖ := by congr 1; ring
          _ ≤ _ := norm_add_le _ _
      have h3 : h_kappa_witness * (m + τ) ≤ h_kappa_witness * (2 * m) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h4 := hT t ht
      calc ‖H t‖ ≤ (2 * h_kappa_witness + 1) * m := by nlinarith
        _ = (2 * h_kappa_witness + 1) * ‖complex_adjoint_map val_le_sup H 0‖ * (1 / 4) ^ val_le_sup := by rw [hm]; ring
  exact condition_translation_by_shift rank_bound_inequality_2

end abc_analytic_foundation.A.abc_exponential_polynomial

namespace abc_analytic_foundation.A

open Complex Metric abc_analytic_foundation.A.abc_exponential_polynomial

theorem wronskian_nonvanishing_implies_condition_holds : abc_analytic_foundation.A.wronskian_nonvanishing_implies_condition := by
  intro N δ g hg
  obtain ⟨K, K0, hK0, hS⟩ := analytic_function_approximation g hg
  obtain ⟨μ1, h_kappa_witness, hB⟩ := abc_analytic_foundation.A.linear_independent_coefficient_bound_corollary ((δ + 1) * (K + 1)) (monomial_power_basis δ K) {v : ℂ | -1 < v.im} {0}
    (1 / 4) upper_half_plane_open upper_half_plane_connected (fun i => (monomial_power_basis_differentiable δ K i).differentiableOn) isCompact_singleton
    (by norm_num) (by norm_num)
    (fun ζ hζ => by rw [Set.mem_singleton_iff.1 hζ]; exact ball_half_radius_in_upper_half_plane) (monomial_power_basis_linear_independent δ K)
  set Q : ℝ := Real.exp 2 with hQ
  set C1 : ℝ := (δ + 1) * (2 * K0 * (2 * Q) ^ (K + 1)) with spectrum_map_comp_4
  set D : ℝ := 4 * Q + 2 * C1 * |h_kappa_witness| * 4 ^ μ1 + 1 with hD
  have h_k0_nonneg : 0 ≤ K0 := by linarith
  have h_nonneg_8 : 0 ≤ C1 := mul_nonneg (by positivity) (mul_nonneg (mul_nonneg zero_le_two h_k0_nonneg)
    (by positivity))
  have h_log_height_nonneg_2 : 0 < Q := Real.exp_pos _
  have hX : 0 ≤ 2 * C1 * |h_kappa_witness| * 4 ^ μ1 := by positivity
  have discriminant_pos : 0 < D := by linarith
  set r1 : ℝ := D⁻¹ with hr1
  have r1_pos_x : 0 < r1 := inv_pos.2 discriminant_pos
  set S : ℝ := -Real.log r1 / (2 * Real.pi) with h_s_def_3
  obtain ⟨μ2, witness_b, hC⟩ := abc_analytic_foundation.A.uniform_nonvanishing_bound_abc_approximation_bounds_3 ((δ + 1) * N) (weighted_monomial_function (δ := δ) g) upper_half_plane_abc_analytic_foundation (power_bound_property S) (1 / 4)
    abc_analytic_foundation.A.abc_covering_taylor.upper_half_plane_is_open_abc_covering_taylor upper_half_plane_is_connected (weighted_monomial_differentiable_on_ball g hg) (rectangular_region_is_compact S) (by norm_num) (by norm_num)
    (fun ζ hζ => ball_subset_x S hζ)
  refine ⟨max μ1 μ2, max (2 * h_kappa_witness + 1) witness_b, fun w hw ζ hζ => ?_⟩
  obtain ⟨h_deriv, has_deriv_re, hasFDeriv_im_of_hasDerivAt⟩ := hζ
  by_cases h_j_bound_4 : ‖e_anticommutation ζ‖ ≤ r1
  · have hq_remaining : ‖e_anticommutation ζ‖ * D ≤ 1 := by
      calc ‖e_anticommutation ζ‖ * D ≤ r1 * D := mul_le_mul_of_nonneg_right h_j_bound_4 discriminant_pos.le
        _ = 1 := inv_mul_cancel₀ discriminant_pos.ne'
    have hn := norm_nonneg (e_anticommutation ζ)
    have integral_valued_implies_bounded_denominator : Real.exp 2 * ‖e_anticommutation ζ‖ ≤ 1 / 4 := by
      have : ‖e_anticommutation ζ‖ * (4 * Q) ≤ ‖e_anticommutation ζ‖ * D := mul_le_mul_of_nonneg_left (by linarith) hn
      rw [← hQ]
      linarith
    have norm_inv_two_rat_le_one : (δ + 1) * (2 * K0 * (2 * Real.exp 2) ^ (K + 1)) * ‖e_anticommutation ζ‖ * |h_kappa_witness| * 4 ^ μ1 ≤ 1 / 2 := by
      have : ‖e_anticommutation ζ‖ * (2 * C1 * |h_kappa_witness| * 4 ^ μ1) ≤ ‖e_anticommutation ζ‖ * D :=
        mul_le_mul_of_nonneg_left (by linarith) hn
      rw [← hQ, ← spectrum_map_comp_4]
      nlinarith
    exact abc_analytic_foundation.A.monotonicity_in_parameters_holds _ _ _ _ _ _ _
      (analytic_approximation_bound_abc_exponential_polynomial g hg K K0 hK0 hS μ1 h_kappa_witness hB w hw ζ hasFDeriv_im_of_hasDerivAt integral_valued_implies_bounded_denominator norm_inv_two_rat_le_one) (le_max_left _ _)
      (le_max_left _ _)
  · have hlt : r1 < Real.exp (-2 * Real.pi * ζ.im) := by
      rw [← abc_analytic_foundation.q_param_norm_formula]
      exact lt_of_not_ge h_j_bound_4
    have nonvanishing_log_representation : Real.log r1 < -2 * Real.pi * ζ.im := by
      have := Real.log_lt_log r1_pos_x hlt
      rwa [Real.log_exp] at this
    have hpi := Real.pi_pos
    have hK : ζ ∈ power_bound_property S := by
      refine ⟨h_deriv, has_deriv_re, hasFDeriv_im_of_hasDerivAt, ?_⟩
      rw [h_s_def_3, le_div_iff₀ (by positivity)]
      linarith
    have hw' : ∃ u ∈ upper_half_plane_abc_analytic_foundation, ∑ p, w (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 *
        weighted_monomial_function (δ := δ) g p u ≠ 0 := by
      obtain ⟨u, hu, h⟩ := hw
      exact ⟨u, hu, by rwa [weighted_sum_expansion_identity]⟩
    have h := hC _ hw' ζ hK
    simp only [weighted_sum_expansion_identity] at h
    exact abc_analytic_foundation.A.monotonicity_in_parameters_holds _ _ _ _ _ _ _ h (le_max_right _ _) (le_max_right _ _)

end abc_analytic_foundation.A
