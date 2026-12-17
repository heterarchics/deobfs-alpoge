import Proofs.ring_hom_instances
import Proofs.entropy_swap_bounds

open scoped NNReal
noncomputable section
namespace multivariate_polynomial_homogeneous.scale_params
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space

section
variable {A : adelic_structure} {q : Nat.Primes} {σ : Type} [Fintype σ] {Z : σ → multivariate_polynomial_homogeneous.integer_field_index} {pt : A.X q}

theorem base_case_diophantine_approximation_construction : approximation_existence_diophantine_approximation_construction Z pt id 0 0 :=
  ⟨1, (by simp [multivariate_polynomial_homogeneous.disagreement_probability_le, probabilistic_independence_bounds.probability_x] : disagreement_probability_le Z Z 0), by simp⟩

theorem approximation_existence_diophantine_approximation_construction.mono {φ : (σ → ℤ) → σ → ℤ} {p δ p' δ' : ℝ}
    (hφ : approximation_existence_diophantine_approximation_construction Z pt φ p δ) (hp : p ≤ p') (hδ : δ ≤ δ') : approximation_existence_diophantine_approximation_construction Z pt φ p' δ' :=
  let ⟨g, hg, hd⟩ := hφ
  ⟨g, hg.trans hp, hd.trans hδ⟩

theorem approximation_existence_diophantine_approximation_construction.comp (morphism_evaluation_at_points : ∀ α, Loc (Z α)) {φ φ' : (σ → ℤ) → σ → ℤ} {p δ p' δ' : ℝ}
    (hφ : approximation_existence_diophantine_approximation_construction Z pt φ p δ) (hφ' : approximation_existence_diophantine_approximation_construction Z pt φ' p' δ') :
    approximation_existence_diophantine_approximation_construction Z pt (φ' ∘ φ) (p + p') (δ + δ') := by
  obtain ⟨g, hg, hd⟩ := hφ
  obtain ⟨g', hg', hd'⟩ := hφ'
  refine ⟨g * g', ?_, ?_⟩
  · have hloc : ∀ β, Loc (compose_integer_map φ' Z β) := fun β =>
      (probabilistic_independence_bounds.Loc.Sub_prod morphism_evaluation_at_points).comp fun v => φ' v β
    rw [g_action_composition_law, add_comm]
    exact approx_congruence_transitive_main _ _ _ _ _ (g_action_preserves_pi_congruence _ _ _ g (fun α => (morphism_evaluation_at_points α).loc_rename g') hloc hg')
      (approx_congruence_composition_proof _ _ _ hg fun β v => φ' v β)
  · calc dist ((g * g') • pt) pt ≤ dist (g • g' • pt) (g • pt) + dist (g • pt) pt := by
          rw [mul_smul]; exact dist_triangle _ _ _
      _ ≤ δ + δ' := by rw [_root_.dist_smul]; linarith

theorem approximation_existence_diophantine_approximation_construction.shift_y {φ : (σ → ℤ) → σ → ℤ} {p δ : ℝ} (nonvanishing_specialization_derivation_wronskian_galois_invarian : A.X q)
    (hφ : approximation_existence_diophantine_approximation_construction Z pt φ p δ) : approximation_existence_diophantine_approximation_construction Z nonvanishing_specialization_derivation_wronskian_galois_invarian φ p (δ + 2 * dist pt nonvanishing_specialization_derivation_wronskian_galois_invarian) := by
  obtain ⟨g, hg, hd⟩ := hφ
  refine ⟨g, hg, ?_⟩
  calc dist (g • nonvanishing_specialization_derivation_wronskian_galois_invarian) nonvanishing_specialization_derivation_wronskian_galois_invarian ≤ dist (g • nonvanishing_specialization_derivation_wronskian_galois_invarian) (g • pt) + dist (g • pt) pt + dist pt nonvanishing_specialization_derivation_wronskian_galois_invarian :=
        dist_triangle4 _ _ _ _
    _ ≤ δ + 2 * dist pt nonvanishing_specialization_derivation_wronskian_galois_invarian := by rw [_root_.dist_smul, dist_comm nonvanishing_specialization_derivation_wronskian_galois_invarian]; linarith

end

section
variable {A : adelic_structure}

private theorem scalar_mul_lipschitz_diophantine_approximation_construction (q : Nat.Primes) (m : ℕ) (x y : A.M.F) :
    dist ((A.pl q).scale_selection ((m : ℝ≥0) • x)) ((A.pl q).scale_selection ((m : ℝ≥0) • y)) ≤ m * dist x y := by
  refine ((A.pl q).norm_map_lipschitz_and_bilinear_bounds _ _).1.trans ?_
  rw [step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (step_function_structure_entropy_decomposition_determinant.proj_distance_le_distance (A.pl q).sub_unit_has_trivial_valuation x y) (Nat.cast_nonneg m)

private theorem division_approximation_bound {k : ℕ} (hk : 1 ≤ k) {e : ℝ} (he : 1 ≤ e) {x z : A.M.F}
    (h : dist ((k : ℝ≥0) • x) z ≤ k * e + k * (2 * e) + 1) :
    dist x ((k : ℝ≥0)⁻¹ • z) ≤ 4 * e := by
  have hk' : (k : ℝ≥0) ≠ 0 := by positivity
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast hk
  conv_lhs => rw [← one_smul ℝ≥0 x, ← inv_mul_cancel₀ hk', mul_smul]
  rw [normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul from_membership he zero_le_one (by linarith : (0 : ℝ) ≤ k)]

end

namespace parameter_data_structure
variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {K : parameter_data_structure d n}

theorem all_hypotheses_bundle_decaying_lambda_parameters.key_approximation_step (h : K.all_hypotheses_bundle_decaying_lambda_parameters) {σ : Type} [Fintype σ]
    [DecidableEq σ] {Z : σ → multivariate_polynomial_homogeneous.integer_field_index} {z : σ → ℝ} {α γ : σ} {a : σ × Fin n → ℝ≥0}
    {y : A.M.F}
    (hc : K.separation_hypothesis Z z α γ a y) :
    K.level.def_finite_exception_set K.μ fun q => ∀ m : ℕ, m * Real.log (q : ℕ) + z γ + K.dist_approx ≤ z α →
      m * Real.log (q : ℕ) ≤ K.J → approximation_existence_diophantine_approximation_construction (A := A) (q := q) Z
        ((A.pl q).scale_selection ((m : ℝ≥0) • y)) (fun v => Function.update v α (v α + ((q : ℕ) : ℤ) ^ m * v γ))
        (K.π / (K.Q : ℝ) ^ 20) (m * K.decaying_lambda 59) := by
  have hb := h.from_parameter_inequality_bounds_2
  obtain ⟨f, hf, B, hB, reduce_polynomial_identity_to_S⟩ := h.extract_from_structure Z z α γ a y hc
  refine ⟨B, hB, fun q hqW h_choose_property m sieve_nonzero_cond left_kernel_of_one_minus_eps => ?_⟩
  have reduce_polynomial_identity_to_S := reduce_polynomial_identity_to_S q hqW h_choose_property m
  have hq : (1 : ℝ) < ((q : ℕ) : ℝ) := by exact_mod_cast q.2.one_lt
  have h_pow_eq_exp_log : (((q : ℕ) ^ m : ℕ) : ℝ) = Real.exp (m * Real.log (q : ℕ)) := by
    rw [Real.exp_nat_mul, Real.exp_log (by linarith), Nat.cast_pow]
  set u : ℕ := (q : ℕ) ^ m with hu
  have h_j_bound_2 : 2 * |((u : ℤ) : ℝ)| * Real.exp (z γ - z α) ≤ K.π / (K.Q : ℝ) ^ 20 := by
    have h1 : |((u : ℤ) : ℝ)| * Real.exp (z γ - z α) ≤ Real.exp (-K.dist_approx) := by
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), h_pow_eq_exp_log, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-K.dist_approx) ≤ K.π / (K.Q : ℝ) ^ 60 := by
      rw [le_div_iff₀ (hb.Q_pow_positive 60), mul_comm]
      exact hb.normalized_squared_norm.2.1
    have h3 := hb.div_Q_pow_anti_le hb.normalized_squared_norm.1.le (show 20 < 60 by norm_num)
    have h4 : 0 ≤ K.π / (K.Q : ℝ) ^ 60 := div_nonneg hb.normalized_squared_norm.1.le (hb.Q_pow_positive 60).le
    rw [mul_assoc]
    linarith
  obtain ⟨g, hg⟩ := prove_additive_coupling_composition Z (linear_combination_update_multivariate_polynomial_homogeneous Z α γ 1 (u : ℤ))
    z 0 _ hc.indexed_family_indep
    (entropy_swap_bound_proved Z z 0 hc.indexed_family_indep α γ hc.ne (u : ℤ))
  have eval_linear_fiber_at_infinity : multivariate_polynomial_homogeneous.disagreement_probability_le (apply_function_to_family g Z) (linear_combination_update_multivariate_polynomial_homogeneous Z α γ 1 (u : ℤ)) (K.π / (K.Q : ℝ) ^ 20) :=
    le_trans hg (by linarith)
  have h_twisted_complement_2 : multivariate_polynomial_homogeneous.disagreement_probability_le (apply_function_to_family g Z) (linear_combination_update_multivariate_polynomial_homogeneous Z α γ 1 (u : ℤ)) K.π :=
    le_trans eval_linear_fiber_at_infinity (div_le_self hb.normalized_squared_norm.1.le (hb.Q_pow_ge_one 20))
  have happ : compose_integer_map (fun v => Function.update v α (v α + ((q : ℕ) : ℤ) ^ m * v γ)) Z =
      linear_combination_update_multivariate_polynomial_homogeneous Z α γ 1 (u : ℤ) := by
    funext β ω
    by_cases hβ : β = α
    · subst hβ
      simp [compose_integer_map, linear_combination_update_multivariate_polynomial_homogeneous, hu]
    · simp [compose_integer_map, linear_combination_update_multivariate_polynomial_homogeneous, hβ]
  refine ⟨g, happ ▸ eval_linear_fiber_at_infinity, ?_⟩
  have from_membership : 1 ≤ K.k := le_trans (by norm_num) hb.nodes.1
  have he1 : 1 ≤ K.decaying_lambda 60 := hb.ge_one_bounded le_rfl
  have bounded_submodule_family := level_bound_and_transfer_existence hb (Z' := linear_combination_update_multivariate_polynomial_homogeneous Z α γ 1 (u : ℤ)) g hc.indexed_family_indep hc.lam_ge_100 hc.card
  have hcc : 1 + 2 ≤ K.Q ^ 59 :=
    le_trans (by norm_num) (hb.Q_pow_gap_exceeds_100_nat (show 0 < 59 by norm_num))
  have hy := representative_condition.single_count_scalar_k hb hc.card_is_finite hc.rep
  have h_row_equiv_eq : linear_combination_update_multivariate_polynomial_homogeneous Z α γ 1 ((0 : ℕ) : ℤ) = Z := by simp [linear_combination_update_multivariate_polynomial_homogeneous]
  have h0 := hf 0 (by simpa using (Real.exp_pos K.J).le)
  rw [h_row_equiv_eq] at h0
  have d0 := representative_condition.approximation_distance_estimates hb bounded_submodule_family.2.1 hy h0 (by norm_num) (by norm_num) hcc
  have polynomial_coefficients_and_size : dist y ((K.k : ℝ≥0)⁻¹ • f 0) ≤ 4 * K.decaying_lambda 60 :=
    division_approximation_bound from_membership he1 ((le_abs_self _).trans (by simpa [d0.2.2.2.2] using d0.1))
  have hgy : K.representative_condition (linear_combination_update_multivariate_polynomial_homogeneous Z α γ 1 (u : ℤ)) ((K.k : ℝ≥0) • a) (g • ((K.k : ℝ≥0) • y))
      (K.k * K.decaying_lambda 60) 99 1 :=
    representative_condition.decrease_index_under_perturbation hb h_twisted_complement_2 (representative_condition.smul hb g hc.indexed_family_indep.1 hy)
  have hU := hf u (by rw [h_pow_eq_exp_log]; exact Real.exp_le_exp.2 left_kernel_of_one_minus_eps)
  have d1 := representative_condition.approximation_distance_estimates hb (bounded_submodule_family.2.2 h_twisted_complement_2) hgy hU (by norm_num) (by norm_num) hcc
  have hcomm : g • ((K.k : ℝ≥0) • y) = (K.k : ℝ≥0) • (g • y) := A.action_commutes_with_smul g _ y
  have A1 : dist (g • y) ((K.k : ℝ≥0)⁻¹ • f u) ≤ 4 * K.decaying_lambda 60 :=
    division_approximation_bound from_membership he1 (hcomm ▸ (le_abs_self _).trans (by simpa [d1.2.2.2.2] using d1.1))
  have norm_sq_eq_x : g • (A.pl q).scale_selection ((m : ℝ≥0) • y) = (A.pl q).scale_selection ((m : ℝ≥0) • (g • y)) := by
    rw [← (A.embed_equivariant q g ((m : ℝ≥0) • y) 0 ((A.pl q).scale_selection 0)).1]
    exact congrArg _ (A.action_commutes_with_smul g _ y)
  have e1 := (scalar_mul_lipschitz_diophantine_approximation_construction q m (g • y) ((K.k : ℝ≥0)⁻¹ • f u)).trans
    (mul_le_mul_of_nonneg_left A1 (Nat.cast_nonneg m))
  have eval_rename_sum_inr_eq_aeval_map := (scalar_mul_lipschitz_diophantine_approximation_construction q m y ((K.k : ℝ≥0)⁻¹ • f 0)).trans
    (mul_le_mul_of_nonneg_left polynomial_coefficients_and_size (Nat.cast_nonneg m))
  rw [dist_comm] at eval_rename_sum_inr_eq_aeval_map reduce_polynomial_identity_to_S
  have mul_le_mul_bound := mul_le_mul_of_nonneg_left (hb.gap_exceeds_100 (show 59 < 60 by norm_num))
    (Nat.cast_nonneg (α := ℝ) m)
  have mem_map_witness : 0 ≤ (m : ℝ) * K.decaying_lambda 60 :=
    mul_nonneg (Nat.cast_nonneg m) (hb.pos_constant_q_pow_bounds_2 60).le
  rw [norm_sq_eq_x]
  calc _ ≤ _ := dist_triangle4 _ ((A.pl q).scale_selection ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • f u))
        ((A.pl q).scale_selection ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • f 0)) _
    _ ≤ m * (4 * K.decaying_lambda 60) + m * K.decaying_lambda 60 + m * (4 * K.decaying_lambda 60) := by gcongr
    _ ≤ m * K.decaying_lambda 59 := by linarith

end parameter_data_structure

end multivariate_polynomial_homogeneous.scale_params
