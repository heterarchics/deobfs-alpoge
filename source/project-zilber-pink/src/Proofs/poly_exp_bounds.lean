module

public import Proofs.lipschitz_sieve_bounds
public import Proofs.linear_form_bound
public import Proofs.modular_points_distance
public import Proofs.modular_approximation
public import Proofs.bounded_injective_residues
public import Proofs.complex_inequality_bounds
public import Proofs.sieve_approximation_bounds_3
public import Proofs.diagonal_height_counting
public import Proofs.sieve_quality_invariants
public import Proofs.scaled_coeff_approx
public import Proofs.continuous_lub_embedding_2

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
namespace polynomial_exponential_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations

theorem polynomial_bound_under_growth {t G e M Λ A K R : ℝ} {c' m : ℕ} (ht : 100 ≤ t) (hG : t ≤ G) (he : 0 < e)
    (coroot_commutes_with_other_e : e ≤ 1 / t) (hM : t ≤ M) (h_poly_coeff_nonneg : 0 ≤ A) (hA : A ≤ M ^ 2) (hK0 : 0 ≤ K) (hK : K ≤ M ^ 61) (r_nonneg : 0 ≤ R)
    (hR : R ≤ 7 * M ^ 6) (hm : 10 * c' + 670 ≤ m) (one_le_lambda : (G / e) ^ 20 ≤ Λ) (rank_exp_bound : M ^ (2 * m) ≤ Λ) :
    ((K + 2) * ((A * G + R + M ^ c') + (A * G + M ^ c') + t ^ 2 + 100)) ^ 10 ≤ Λ := by
  have hM1 : 1 ≤ M := by linarith
  have h_min_spec : 0 ≤ G := by linarith
  have hP : ∀ {a b : ℕ}, a ≤ b → M ^ a ≤ M ^ b := fun h => pow_le_pow_right₀ hM1 h
  have combined_geometry_hyp : 0 ≤ M ^ (c' + 6) := by positivity
  have one_le_pow_7 : 1 ≤ M ^ (c' + 6) := one_le_pow₀ hM1
  have hb1 : M ^ 2 ≤ M ^ (c' + 6) := hP (by omega)
  have hb2 : M ^ 6 ≤ M ^ (c' + 6) := hP (by omega)
  have h_growth_bound_12 : M ^ c' ≤ M ^ (c' + 6) := hP (by omega)
  have height_of_pair_u_one : t ^ 2 + 100 ≤ 2 * M ^ 2 := by nlinarith
  have hS : (A * G + R + M ^ c') + (A * G + M ^ c') + t ^ 2 + 100 ≤ 13 * G * M ^ (c' + 6) := by
    have h1 : A * G ≤ G * M ^ (c' + 6) := by
      have := mul_le_mul_of_nonneg_left (hA.trans hb1) h_min_spec
      linarith [mul_comm A G]
    have h2 : R ≤ 7 * G * M ^ (c' + 6) := by nlinarith
    have h3 : M ^ c' ≤ G * M ^ (c' + 6) := by nlinarith
    have h4 : t ^ 2 + 100 ≤ 2 * G * M ^ (c' + 6) := by nlinarith
    nlinarith
  have hK2 : K + 2 ≤ 3 * M ^ 61 := by
    have : 1 ≤ M ^ 61 := one_le_pow₀ hM1
    linarith
  have nonneg_sum : 0 ≤ (A * G + R + M ^ c') + (A * G + M ^ c') + t ^ 2 + 100 := by positivity
  have hX : (K + 2) * ((A * G + R + M ^ c') + (A * G + M ^ c') + t ^ 2 + 100) ≤ 39 * G * M ^ (c' + 67) := by
    calc (K + 2) * ((A * G + R + M ^ c') + (A * G + M ^ c') + t ^ 2 + 100)
        ≤ (3 * M ^ 61) * (13 * G * M ^ (c' + 6)) := mul_le_mul hK2 hS nonneg_sum (by positivity)
      _ = 39 * G * M ^ (c' + 67) := by ring
  have h_log_height_nonneg_3 : 0 ≤ (K + 2) * ((A * G + R + M ^ c') + (A * G + M ^ c') + t ^ 2 + 100) := by positivity
  have hte : t ≤ 1 / e := by
    rw [le_div_iff₀ he]
    have := mul_le_mul_of_nonneg_left coroot_commutes_with_other_e (by linarith : (0 : ℝ) ≤ t)
    rw [mul_one_div_cancel (by linarith)] at this
    linarith
  have q_pow_scaled_lambda : (39 : ℝ) * G ≤ G / e := by
    rw [div_eq_mul_one_div]
    nlinarith
  have hQ : (39 * G * M ^ (c' + 67)) ^ 10 ≤ (G / e) ^ 10 * M ^ m := by
    calc (39 * G * M ^ (c' + 67)) ^ 10 = (39 * G) ^ 10 * M ^ (10 * c' + 670) := by ring
      _ ≤ (G / e) ^ 10 * M ^ m :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) q_pow_scaled_lambda 10) (hP hm) (by positivity) (by positivity)
  have h_norm_nonzero : 0 ≤ Λ := le_trans (by positivity) one_le_lambda
  have g_pow_bound_2 : (G / e) ^ 10 * M ^ m ≤ Λ := by
    have hsq : ((G / e) ^ 10 * M ^ m) ^ 2 ≤ Λ ^ 2 := by
      calc ((G / e) ^ 10 * M ^ m) ^ 2 = (G / e) ^ 20 * M ^ (2 * m) := by ring
        _ ≤ Λ * Λ := mul_le_mul one_le_lambda rank_exp_bound (by positivity) h_norm_nonzero
        _ = Λ ^ 2 := by ring
    exact le_of_pow_le_pow_left₀ two_ne_zero h_norm_nonzero hsq
  calc ((K + 2) * ((A * G + R + M ^ c') + (A * G + M ^ c') + t ^ 2 + 100)) ^ 10
      ≤ (39 * G * M ^ (c' + 67)) ^ 10 := pow_le_pow_left₀ h_log_height_nonneg_3 hX 10
    _ ≤ Λ := hQ.trans g_pow_bound_2

theorem rational_function_bound_polynomial_exponential_bounds {t K Λ : ℝ} (ht : 100 ≤ t) (hK0 : 0 ≤ K) (hK : K ≤ t ^ 61) (hΛ : t ^ 187 ≤ Λ) :
    1 / 10 + (K + 1) * ((t ^ 190)⁻¹ + 4 * (K + 1) ^ 2 * (t ^ 2 + 1) / Λ) ≤ 1 / 2 := by
  have main_hypothesis_bundle_instance : 1 ≤ t := by linarith
  have h_q_pow_le_t_2 : 1 ≤ t ^ 61 := one_le_pow₀ main_hypothesis_bundle_instance
  have hK1 : K + 1 ≤ 2 * t ^ 61 := by linarith
  have h_t_pow_ge : 10000 ≤ t ^ 129 := by
    have : t ^ 2 ≤ t ^ 129 := pow_le_pow_right₀ main_hypothesis_bundle_instance (by norm_num)
    nlinarith
  have pow_split_190 : t ^ 190 = t ^ 61 * t ^ 129 := by ring
  have h_t_pow_pos : 0 < t ^ 190 := by positivity
  have hA : (K + 1) * (t ^ 190)⁻¹ ≤ 1 / 100 := by
    rw [← div_eq_mul_inv, div_le_iff₀ h_t_pow_pos, pow_split_190]
    nlinarith
  have h_norm_nonzero : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have h_pow_nonneg_5 : 0 ≤ t ^ 185 := by positivity
  have pow_split_187 : t ^ 187 = t ^ 185 * t ^ 2 := by ring
  have h_poly_ineq_2 : (K + 1) ^ 3 ≤ (2 * t ^ 61) ^ 3 := pow_le_pow_left₀ (by linarith) hK1 3
  have hB : (K + 1) * (4 * (K + 1) ^ 2 * (t ^ 2 + 1) / Λ) ≤ 1 / 100 := by
    have heq : (K + 1) * (4 * (K + 1) ^ 2 * (t ^ 2 + 1) / Λ) = 4 * (K + 1) ^ 3 * (t ^ 2 + 1) / Λ := by ring
    rw [heq, div_le_iff₀ h_norm_nonzero]
    have height_of_pair_u_one : t ^ 2 + 1 ≤ 2 * t ^ 2 := by nlinarith
    have z_sub_x_ne_zero : (2 * t ^ 61) ^ 3 = 8 * t ^ 183 := by ring
    have hX : 4 * (K + 1) ^ 3 * (t ^ 2 + 1) ≤ 64 * t ^ 185 := by
      calc 4 * (K + 1) ^ 3 * (t ^ 2 + 1) ≤ 4 * (8 * t ^ 183) * (2 * t ^ 2) := by
            apply mul_le_mul (by nlinarith) height_of_pair_u_one (by positivity) (by positivity)
        _ = 64 * t ^ 185 := by ring
    have h_norm_sq_nonneg : 10000 ≤ t ^ 2 := by nlinarith
    nlinarith
  nlinarith

theorem product_bound_small {t C τ e : ℝ} (ht : 100 ≤ t) (valuation_compat_2 : 0 ≤ C) (hC : C ≤ t) (g_nonzero_tau : 0 ≤ τ) (hτ : τ ≤ (e / t) ^ 4)
    (he : 0 < e) (coroot_commutes_with_other_e : e ≤ 1 / t) : 8 * C * (τ / 4) ≤ 1 / 2 := by
  have height_of_finite_family_nonneg : 0 < t := by linarith
  set s := e / t with hs
  have hs0 : 0 ≤ s := by positivity
  have height_one_spectrum_of_maximal : t * s = e := by rw [hs]; field_simp
  have hinv : 1 / t ≤ 1 / 100 := by
    rw [div_le_div_iff₀ height_of_finite_family_nonneg (by norm_num)]; linarith
  have hts' : t * s ≤ 1 / 100 := by linarith
  have hs1 : s ≤ 1 := by
    have : s ≤ t * s := by nlinarith
    linarith
  have h_unit_valuation : s ^ 3 ≤ 1 := pow_le_one₀ hs0 hs1
  have norm_bound_6 : C * τ ≤ t * s ^ 4 := mul_le_mul hC hτ g_nonzero_tau height_of_finite_family_nonneg.le
  have : t * s ^ 4 = (t * s) * s ^ 3 := by ring
  have h2 : t * s ^ 4 ≤ 1 / 100 := by
    rw [this]
    calc t * s * s ^ 3 ≤ (1 / 100) * 1 := mul_le_mul hts' h_unit_valuation (by positivity) (by norm_num)
      _ = 1 / 100 := by ring
  nlinarith

theorem main_approximation_bound_polynomial_exponential_bounds (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters) {c' k : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀]
    [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) {a : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0}
    (hst : ∀ α, decreasing_truncated_sequence_prop sc.n (a α)) {matrix_entrywise_analytic_analytic_matrix_implicit_function lo hi : ℝ} {N : ℕ} [NeZero N] {X : saturation_set → ZMod N}
    {algebraic_closure_Q_in_C : σ₀ ⊕ σ₁ → ℕ} [∀ β, NeZero (algebraic_closure_Q_in_C β)] {U : ∀ β, saturation_set → ZMod (algebraic_closure_Q_in_C β)}
    (hT : 100 ≤ sc.T) (h_pow_bound_10 : sc.T ^ (100 * c' + 10000) ≤ g.β)
    (upper_bound_le_iter : (g.β * sc.T) ^ (100 * c' + 10000) ≤ sc.ω.Λ) (h_bound_param : g.β ≤ matrix_entrywise_analytic_analytic_matrix_implicit_function) (h_bound_21 : matrix_entrywise_analytic_analytic_matrix_implicit_function ≤ g.β * sc.T ^ 2)
    (h_hi_le_g_beta_t_sq : hi ≤ g.β * sc.T ^ 2) (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ sc.T)
    (h_ceil_t_pow_bound : (k : ℝ) ≤ sc.T ^ 61) (k_at_least_three : 3 ≤ k) {b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0}
    (b_def_3 : b = matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • a) (hb : ∀ α, decreasing_truncated_sequence_prop sc.n (b α))
    (h_b_le_approx : ∀ α m μ, (b α m μ : ℝ) ≤ g.β * sc.T ^ 2) (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < sc.lo)
    (prime_lower_bound : ∀ P ∈ sc.ω.S, sc.lo ≤ (P : ℝ)) (norm_eq_self_2 : ∀ P ∈ sc.ω.S, sc.n * Real.log P ≤ sc.T)
    (h_b_monotone : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ)
    (third_component_4 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    {V : Option (σ₀ ⊕ σ₁) → saturation_set → ℤ} (poly_inequality : V none = inv_apply_2 X) (hVU : ∀ β, V (some β) = inv_apply_2 (U β))
    (loc_instance_2 : ∀ α, Loc (V α))
    (evasion_condition : ∀ P ∈ sc.ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → saturation_set → ZMod ((P : ℕ) ^ sc.n), valid_modular_assignment (sc.τ / 4) E V)
    {cN : Fin k → ℤ} (c_injective : Function.Injective cN) (log_norm_sub_log_two : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ sc.T ^ 2)
    (D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M k) {R₀ : ℕ} (h_r0_def : R₀ = ⌈2 * matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.T ^ 4⌉₊ + 4) (h_valuation_bound_5 : ∀ v, D.g v = foldr_update (cN v))
    (coproduct_pair_prop : ∀ v, D.R v = R₀) (hfin : ∀ v, w.A.finite_step_range_condition (D.z v)) (hD : ∀ v, w.d.D (D.z v) ≤ (g.β * sc.T) ^ c')
    (almost_every : ∀ v, sc.ω.weight_exception_sum_bound (sc.T ^ 190)⁻¹ fun P => ∀ E : Option (σ₀ ⊕ σ₁) → saturation_set → ZMod ((P : ℕ) ^ sc.n),
      valid_modular_assignment (sc.τ / 4) E V → dist (w.A.field_map P (D.z v))
        (w.cone_module_from_family P sc.n b (update_add_multiple_additive_combinatorics_sieve E none (some (.inr j)) (cN v : ZMod ((P : ℕ) ^ sc.n)))) ≤
          g.β * (sc.T ^ 190)⁻¹)
    (u₁ : ℤ) (V₁ : saturation_set → ℤ) (y : w.A.M.F) (hu₁ : Real.log (1 + |(u₁ : ℝ)|) ≤ sc.T) (h_u_mem : ∀ v, cN v ≠ u₁)
    (injective_mod_p : sc.ω.weight_exception_sum_bound (4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) (fun P =>
        (Function.Injective fun v => (cN v : ZMod (P : ℕ))) ∧ ∀ v, (cN v : ZMod (P : ℕ)) ≠ u₁))
    (hV₁ : Loc V₁) (h_intro_100 : probability_x (fun ω => V₁ ω ≠ inv_apply_2 X ω + u₁ * inv_apply_2 (U (.inr j)) ω) ≤ sc.τ / 4)
    (hy : w.good_reduction_element sc a (fun α => α.elim V₁ fun β => inv_apply_2 (U β)) y) :
    dist ((k : ℝ≥0)⁻¹ • (D.prime_power_vanishing.box_sum_over_finite_set ((u₁ : ℚ), 1)).is_rat_of) (matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • y) ≤
      3 * (g.β * (sc.T ^ 190)⁻¹ + matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.e) + 2 * (g.β * sc.T ^ 2) * sc.T ^ 2 / k + 10 := by
  have analytic_approx_3 : (1 : ℝ) ≤ sc.T := by linarith
  have h_indep_family_2 : sc.T ≤ sc.T ^ 2 := by nlinarith
  have one_le_exp_beta : 1 ≤ g.β := le_trans (one_le_pow₀ analytic_approx_3) h_pow_bound_10
  have h_sup_nonneg : 0 ≤ matrix_entrywise_analytic_analytic_matrix_implicit_function := by linarith
  have const_coeff_one : (1 : ℝ) ≤ g.β * sc.T ^ 2 := by nlinarith
  obtain ⟨hy0, hyA, is_step_fn⟩ := scaled_point_approximation w sc hst hy h_sup_nonneg
  have h_norm_nonzero : 0 < sc.ω.Λ := sc.ω.h_lambda_positive
  have hε0 : 0 ≤ 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ := by positivity
  have epsilon_minus_one_mem : 0 ≤ (sc.T ^ 190)⁻¹ := by positivity
  have hG : sc.T ≤ sc.G := sc.t_upper_bound
  have h_min_spec : 0 ≤ sc.G := by linarith
  have g_norm_bound : 0 ≤ matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.G := mul_nonneg h_sup_nonneg h_min_spec
  have hM : sc.T ≤ g.β * sc.T := by nlinarith
  have combined_geometry_hyp : 0 ≤ (g.β * sc.T) ^ c' := by positivity
  have g_nonzero_tau : 0 ≤ sc.τ := sc.tau_positive.le
  have h_trivial_implies_inclusion : sc.T ^ 187 ≤ sc.ω.Λ := by
    refine le_trans ?_ upper_bound_le_iter
    calc sc.T ^ 187 ≤ sc.T ^ (100 * c' + 10000) := pow_le_pow_right₀ analytic_approx_3 (by omega)
      _ ≤ (g.β * sc.T) ^ (100 * c' + 10000) := pow_le_pow_left₀ (by linarith) hM _
  have hR₀ : (R₀ : ℝ) ≤ 7 * (g.β * sc.T) ^ 6 := by
    have hc : ((⌈2 * matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.T ^ 4⌉₊ : ℕ) : ℝ) < 2 * matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.T ^ 4 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have reduction_coordinate_height_dichotomy : matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.T ^ 4 ≤ (g.β * sc.T) ^ 6 := by
      have h_beta_le_pow_six : g.β ≤ g.β ^ 6 := le_self_pow₀ one_le_exp_beta (by norm_num)
      calc matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.T ^ 4 ≤ (g.β * sc.T ^ 2) * sc.T ^ 4 := mul_le_mul_of_nonneg_right h_bound_21 (by positivity)
        _ = g.β * sc.T ^ 6 := by ring
        _ ≤ g.β ^ 6 * sc.T ^ 6 := mul_le_mul_of_nonneg_right h_beta_le_pow_six (by positivity)
        _ = (g.β * sc.T) ^ 6 := by ring
    have h1 : (1 : ℝ) ≤ (g.β * sc.T) ^ 6 := one_le_pow₀ (by linarith)
    rw [h_r0_def]
    push_cast
    linarith
  have h_complex_ineq : (((k : ℝ) + 2) * ((matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.G + R₀ + (g.β * sc.T) ^ c') + (matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.G + (g.β * sc.T) ^ c') +
      sc.T ^ 2 + 100)) ^ 10 ≤ sc.ω.Λ := by
    refine polynomial_bound_under_growth (t := sc.T) (M := g.β * sc.T) (m := 50 * c' + 5000) hT hG sc.chain_edge_lengths_positive sc.degree_bound_under_map_over_morphism hM h_sup_nonneg
      ?_ (Nat.cast_nonneg _) ?_ (Nat.cast_nonneg _) hR₀ (by omega) sc.scale_bound ?_
    · calc matrix_entrywise_analytic_analytic_matrix_implicit_function ≤ g.β * sc.T ^ 2 := h_bound_21
        _ ≤ g.β ^ 2 * sc.T ^ 2 := mul_le_mul_of_nonneg_right (le_self_pow₀ one_le_exp_beta (by norm_num)) (by positivity)
        _ = (g.β * sc.T) ^ 2 := by ring
    · exact h_ceil_t_pow_bound.trans (pow_le_pow_left₀ (by linarith) hM _)
    · rw [show 2 * (50 * c' + 5000) = 100 * c' + 10000 by ring]
      exact upper_bound_le_iter
  have h_diff_on_entries : (fun α => Option.elim α V₁ fun β => V (some β)) = fun α => α.elim V₁ fun β => inv_apply_2 (U β) := by
    funext α
    cases α with
    | none => rfl
    | some β => exact hVU β
  have hx : sc.ω.weight_exception_sum_bound (1 / 10) fun P => ∀ E' : Option (σ₀ ⊕ σ₁) → saturation_set → ZMod ((P : ℕ) ^ sc.n),
      valid_modular_assignment sc.τ E' (fun α => Option.elim α V₁ fun β => V (some β)) →
        dist (w.A.field_map P (matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • y)) (w.cone_module_from_family P sc.n b E') ≤ matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.e := by
    rw [h_diff_on_entries, b_def_3]
    exact is_step_fn
  have h_prob_deviation_bound : probability_x (fun ω => V₁ ω ≠ V none ω + u₁ * V (some (.inr j)) ω) ≤ sc.τ / 4 := by
    rw [poly_inequality, hVU]
    exact h_intro_100
  have iterated_tower_bounds_3 : (1 : ℝ) ≤ sc.T ^ 2 := le_trans analytic_approx_3 h_indep_family_2
  have h_epsilon_bound_2 : 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ ≤
      (sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ := le_add_of_nonneg_left epsilon_minus_one_mem
  have h_phi_expand : (sc.T ^ 190)⁻¹ ≤ (sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ :=
    le_add_of_nonneg_right hε0
  have mul_inv_cancel_3 : ∀ v, (D.R v : ℝ) ≤ matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.G + R₀ + (g.β * sc.T) ^ c' := fun v => by
    rw [coproduct_pair_prop v]; linarith only [g_norm_bound, combined_geometry_hyp]
  have h_etale_chart : ∀ v, w.d.D (D.z v) ≤ matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.G + (g.β * sc.T) ^ c' := fun v => by
    linarith only [hD v, g_norm_bound]
  have hτ' : 2 * (sc.τ / 4) + sc.τ / 4 ≤ sc.τ := by linarith only [g_nonzero_tau]
  have h_scaling_3 : 0 ≤ sc.τ / 4 := by linarith only [g_nonzero_tau]
  have h_coeff_bounded_2 : matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.G ≤ matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.G + R₀ + (g.β * sc.T) ^ c' := by
    have : (0 : ℝ) ≤ R₀ := Nat.cast_nonneg _
    linarith only [combined_geometry_hyp, this]
  have hAB : matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.G ≤ matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.G + (g.β * sc.T) ^ c' := le_add_of_nonneg_right combined_geometry_hyp
  have h_nonzero_implies : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → μ ≤ g.β * sc.T ^ 2 ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ :=
    fun m μ hd => ⟨((third_component_4 m μ hd).1.2).trans h_hi_le_g_beta_t_sq, (third_component_4 m μ hd).2⟩
  have hn2 : ∀ P ∈ sc.ω.S, sc.n * Real.log P ≤ sc.T ^ 2 := fun P hP => (norm_eq_self_2 P hP).trans h_indep_family_2
  have h_ae_mono := prime_weight_structure.weight_exception_sum_bound.mono _ injective_mod_p h_epsilon_bound_2 fun P _ hP => hP
  have coord_compatible := fun v => prime_weight_structure.weight_exception_sum_bound.mono _ (almost_every v) h_phi_expand fun P _ hP => hP
  have y_in_adjoin := main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono w hyA h_coeff_bounded_2 hAB le_rfl
  have h_log_cubed_eq_3 := rational_function_bound_polynomial_exponential_bounds hT (Nat.cast_nonneg _) h_ceil_t_pow_bound h_trivial_implies_inclusion
  have h_measure_bound_3 := product_bound_small hT (Nat.cast_nonneg _) hcard g_nonzero_tau sc.tau_le_bound_2 sc.chain_edge_lengths_positive sc.degree_bound_under_map_over_morphism
  exact main_approximation_bound_additive_combinatorics_sieve_3 w iterated_tower_bounds_3 hn2 j (hcard.trans h_indep_family_2) b hb const_coeff_one h_b_le_approx hsupp prime_lower_bound h_b_monotone k_at_least_three h_nonzero_implies V loc_instance_2 evasion_condition cN c_injective
    u₁ h_u_mem log_norm_sub_log_two (hu₁.trans h_indep_family_2) h_ae_mono D h_valuation_bound_5 mul_inv_cancel_3 hfin h_etale_chart coord_compatible hV₁ h_prob_deviation_bound hτ' hy0 y_in_adjoin hx h_log_cubed_eq_3 h_scaling_3 h_measure_bound_3 h_complex_ineq

theorem auxiliary_inequalities_collection {T β matrix_entrywise_analytic_analytic_matrix_implicit_function e hi : ℝ} {c k : ℕ} (hc : 200 ≤ c) (hT : 100 ≤ T) (hβ : T ^ c ≤ β)
    (h_sup_nonneg : 0 ≤ matrix_entrywise_analytic_analytic_matrix_implicit_function) (h_bound_21 : matrix_entrywise_analytic_analytic_matrix_implicit_function ≤ β * T ^ 2) (he0 : 0 < e) (he : e ≤ (T ^ c)⁻¹) (hhi : hi ≤ β * T ^ 2)
    (hk : T ^ 60 ≤ k) :
    0 ≤ β * T ^ 2 ∧ 0 ≤ matrix_entrywise_analytic_analytic_matrix_implicit_function * e ∧ matrix_entrywise_analytic_analytic_matrix_implicit_function * e ≤ β / T ^ 10 ∧ 0 ≤ β * (T ^ 190)⁻¹ ∧ β * (T ^ 190)⁻¹ ≤ β / T ^ 10 ∧
      ((⌈2 * matrix_entrywise_analytic_analytic_matrix_implicit_function * T ^ 4⌉₊ + 4 : ℕ) : ℝ) ≤ 3 * β * T ^ 6 ∧ 2 * hi / k ≤ β / T ^ 2 ∧ 1 ≤ β / T ^ 10 ∧
      T ^ 200 ≤ β := by
  have valuation_subring_integral : (0 : ℝ) < T := by linarith
  have analytic_approx_3 : (1 : ℝ) ≤ T := by linarith
  have h_n0_lower : T ^ 200 ≤ β := le_trans (pow_le_pow_right₀ analytic_approx_3 hc) hβ
  have h1 : (1 : ℝ) ≤ T ^ 200 := one_le_pow₀ analytic_approx_3
  have beta_ne_zero : 0 < β := by linarith
  have h_iterate_sum_bound : T ^ 12 ≤ T ^ c := pow_le_pow_right₀ analytic_approx_3 (by omega)
  refine ⟨by positivity, mul_nonneg h_sup_nonneg he0.le, ?_, by positivity, ?_, ?_, ?_, ?_, h_n0_lower⟩
  · calc matrix_entrywise_analytic_analytic_matrix_implicit_function * e ≤ (β * T ^ 2) * (T ^ 12)⁻¹ :=
          mul_le_mul h_bound_21 (he.trans (inv_anti₀ (by positivity) h_iterate_sum_bound)) he0.le (by positivity)
      _ = β / T ^ 10 := by field_simp
  · rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx_3 (by norm_num))) beta_ne_zero.le
  · have hc1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 2 * matrix_entrywise_analytic_analytic_matrix_implicit_function * T ^ 4)
    have h4 : matrix_entrywise_analytic_analytic_matrix_implicit_function * T ^ 4 ≤ β * T ^ 6 := by
      calc matrix_entrywise_analytic_analytic_matrix_implicit_function * T ^ 4 ≤ β * T ^ 2 * T ^ 4 := mul_le_mul_of_nonneg_right h_bound_21 (by positivity)
        _ = β * T ^ 6 := by ring
    have reduction_coordinate_height_dichotomy : (100 : ℝ) ≤ T ^ 6 := le_trans hT (le_self_pow₀ analytic_approx_3 (by norm_num))
    have h5 : 5 ≤ β * T ^ 6 := by nlinarith
    push_cast
    linarith
  · have transition_matrix_existence : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk
    rw [div_le_div_iff₀ transition_matrix_existence (by positivity)]
    have h_pow_le_pow_2 : (2 : ℝ) ≤ T ^ 56 := le_trans (by linarith) (le_self_pow₀ analytic_approx_3 (by norm_num))
    have h_div_le_self : T ^ 60 = T ^ 4 * T ^ 56 := by ring
    have cumulative_implication_4 : 0 ≤ T ^ 4 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h_pow_le_pow_2 (mul_nonneg beta_ne_zero.le cumulative_implication_4), mul_le_mul_of_nonneg_left hk beta_ne_zero.le]
  · rw [le_div_iff₀ (by positivity), one_mul]
    exact le_trans (pow_le_pow_right₀ analytic_approx_3 (by omega)) hβ

end polynomial_exponential_bounds
end additive_combinatorics_sieve
