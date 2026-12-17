module
public import Proofs.zmod_tuple_bijections
public import Proofs.step_function_norm_bounds
public import Proofs.rational_approximation_bounds_5
public import Proofs.entropy_log_bound
public import Proofs.zmod_sieve_equidistribution

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.morphism_structure

open spectral_character_approximation.Filter

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds

theorem approximate_cover_sum_bound {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {R δ : ℝ}
    (l : List w.A.M.F) (h : ∀ x ∈ l, ∃ u : w.A.M.F, step_function_threshold_probabilistic_independence_bounds u R ∧ dist u x ≤ δ) :
    ∃ u : w.A.M.F, step_function_threshold_probabilistic_independence_bounds u (l.length * R) ∧ dist u (l.foldr (· ⊞₂ ·) 0) ≤ l.length * δ := by
  induction l with
  | nil => exact ⟨0, by simpa using lattice_element_bounds_and_evaluations.zero_is_bounded_equidistribution_approximation (le_refl (0:ℝ)), by simp⟩
  | cons a t ih =>
    obtain ⟨u, hu, hd⟩ := h a (by simp)
    obtain ⟨u', hu', hd'⟩ := ih (fun x hx => h x (by simp [hx]))
    refine ⟨u ⊞₂ u', ?_, ?_⟩
    · have := hu.box hu'
      simp only [List.length_cons, Nat.cast_succ]
      convert this using 1; ring
    · simp only [List.foldr_cons, List.length_cons, Nat.cast_succ]
      calc dist (u ⊞₂ u') (a ⊞₂ t.foldr (· ⊞₂ ·) 0) ≤ dist u a + dist u' (t.foldr (· ⊞₂ ·) 0) := normed_smul_metric_space.op_lipschitz _ _ _ _
        _ ≤ δ + t.length * δ := add_le_add hd hd'
        _ = (t.length + 1) * δ := by ring

theorem smul_bounded_existence {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ Φ : Type} [Fintype Γ] {m : ℕ} (v : option_int_type) (T : Γ → Φ × Fin (m + 1) → ℤ)
    (c : ℝ≥0) {σ δ : ℝ} (hσ : 1 ≤ σ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hH : ∀ X : product_finite_type → Γ, uniform_random_variable X → ∀ i < m, H (fun o => filter_truncation v i (T (X o))) ≤ σ ^ 2) :
    matrix_word_data.approximable_by_ball (approximation_data_field_sieve_construction.smul c (make_filter_object (w := w) m v T)) (c * (m * (20 * σ * (1 + Real.log (σ / δ))))) (c * (m * δ)) := by
  intro X hX
  have hl : ∀ x ∈ ((Finset.range m).toList.map fun i => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => filter_truncation v i (T (X o))),
      ∃ u : w.A.M.F, step_function_threshold_probabilistic_independence_bounds u (20 * σ * (1 + Real.log (σ / δ))) ∧ dist u x ≤ δ := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hi' : i < m := by simpa using hi
    obtain ⟨y, hy, h_directed, -⟩ := rational_approximation_of_family w.f_prime_additive (Z := fun o => filter_truncation v i (T (X o)))
      (Loc.comp hX.1 (fun x => filter_truncation v i (T x))) hσ hδ hδ₁ (hH X hX i hi')
    exact ⟨y, hy.range, h_directed⟩
  obtain ⟨u, hu, hd⟩ := approximate_cover_sum_bound _ hl
  have hlen : (((Finset.range m).toList.map fun i => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => filter_truncation v i (T (X o))).length : ℝ) = m := by
    simp
  rw [hlen] at hu hd
  refine ⟨c • u, ?_, ?_⟩
  · simpa [mul_assoc] using hu.smul c
  · show dist (c • u) (c • filter_family_construction v T X) ≤ _
    rw [normed_smul_metric_space.dist_smul_nnreal]
    exact mul_le_mul_of_nonneg_left hd c.2

theorem covering_bound_from_injective_finset {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {κ m N : ℕ} [NeZero N] {𝓔 : Finset (is_norm_on_R2 κ m → ℤ)}
    (hinj : Function.Injective (lifted_eval 𝓔 N)) {pairwise_ord_bounded : ℝ} (h1 : 1 ≤ pairwise_ord_bounded) (hR : ∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ pairwise_ord_bounded)
    (v : option_int_type) (c : ℝ≥0) {σ δ : ℝ} (hσ : 1 ≤ σ) (h_sigma_8 : κ * (m + 1) * Real.log (3 * pairwise_ord_bounded) ≤ σ ^ 2)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    matrix_word_data.approximable_by_ball (approximation_data_field_sieve_construction.smul c (make_filter_object (w := w) m v (lifted_eval 𝓔 N))) (c * (m * (20 * σ * (1 + Real.log (σ / δ)))))
      (c * (m * δ)) :=
  smul_bounded_existence v _ c hσ hδ hδ₁ fun X hX i _ =>
    (entropy_deterministic_map hX.1 (fun ω ω' h => by simp only [h])).trans
      ((injective_evaluation_entropy_bound.entropy_log_bound_injective_evaluation_entropy_bound hinj h1 hR X hX).trans h_sigma_8)

theorem covering_bound_full_hypothesis {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} (hc : 1 ≤ c)
    {ε Θ : ℝ} {r κ m N : ℕ} [NeZero N] {ϖ : ℝ≥0} {i₀ kl uniform_zero_bound : ℕ}
    (h_intro_43 : lifting_structure_weighted_triple_approximation 8 c sc g ε Θ r κ m N ϖ i₀ kl uniform_zero_bound)
    {𝓔 : Finset (is_norm_on_R2 κ m → ℤ)} (hinj : Function.Injective (lifted_eval 𝓔 N))
    {pairwise_ord_bounded : ℝ} (h_lifted_eval_bound : ∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ pairwise_ord_bounded) (h_log_pow_eq : Real.log pairwise_ord_bounded ≤ Θ ^ 2)
    {R : ℕ} (hR1 : (ϖ : ℝ) * Θ ^ 8 ≤ R) (hϖ : 0 < (ϖ : ℝ))
    {sc' : sieve_parameter_context} (hT : sc'.T = sc.T) (v : option_int_type) :
    matrix_word_data.approximable_by_ball (approximation_data_field_sieve_construction.smul (mk_renaming_perm v) (make_filter_object (w := w) m v (lifted_eval 𝓔 N))) (R / ϖ) (zmod_equidistribution_main.sieve_decay_power sc' 2) := by
  have hΘ : (100 : ℝ) ≤ Θ := h_intro_43.hundred_le_Theta
  have hm1 : 1 ≤ m := h_intro_43.m_ge_one
  have h_mul_le_mul_6 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have h_m_le_theta : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast h_intro_43.m_le_r) h_intro_43.r_le
  have kappa_le_theta : (κ : ℝ) ≤ Θ := h_intro_43.kappa_le_theta_3
  have upper_tail_sup_2 : (100 : ℝ) ≤ sc'.T := sc'.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < sc'.T := by linarith
  have h_log_abs_norm : Real.log sc'.T ≤ Θ := by
    have hε0 : 0 < ε := h_intro_43.ε_pos
    have epsilon_minus_one_mem : ε ≤ 1 / 10 := h_intro_43.epsilon_upper_bound_one_over_hundred
    have z_sub_x_ne_zero : (1 : ℝ) ≤ 8 / ε := by rw [le_div_iff₀ hε0]; linarith
    have hp : (1 : ℝ) ≤ (8 / ε) ^ r := one_le_pow₀ z_sub_x_ne_zero
    have h_continuous_3 : sc.T ≤ sc.T ^ c := le_self_pow₀ (by rw [← hT]; linarith) (by omega)
    have hN := h_intro_43.n_at_least_eight
    push_cast at hN
    have h_degree_le_n : sc'.T ≤ (N : ℝ) := by
      rw [hT]
      have : sc.T ^ c ≤ (8 / ε) ^ r * sc.T ^ c := le_mul_of_one_le_left (by rw [← hT] at *; positivity) hp
      linarith
    exact (Real.log_le_log valuation_subring_integral h_degree_le_n).trans h_intro_43.log_n_bound_2
  set h_max_ord : ℝ := max pairwise_ord_bounded 1 with max_bound_def
  have h1 : 1 ≤ h_max_ord := le_max_right _ _
  have hR' : ∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ h_max_ord := fun x α => (h_lifted_eval_bound x α).trans (le_max_left _ _)
  have imaginary_part_lower : Real.log h_max_ord ≤ Θ ^ 2 := by
    rcases le_total pairwise_ord_bounded 1 with h | h
    · rw [max_bound_def, max_eq_right h, Real.log_one]; positivity
    · rw [max_bound_def, max_eq_left h]; exact h_log_pow_eq
  set σ : ℝ := 2 * Θ ^ 2 with sigma_def
  have hσ : 1 ≤ σ := by nlinarith
  have h_sigma_8 : (κ : ℝ) * (m + 1) * Real.log (3 * h_max_ord) ≤ σ ^ 2 := by
    have h_witness_37 : Real.log (3 * h_max_ord) ≤ Θ ^ 2 + 2 := by
      rw [Real.log_mul (by norm_num) (by linarith)]
      have : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      linarith
    have h_last_bound_3 : 0 ≤ Real.log (3 * h_max_ord) := Real.log_nonneg (by linarith)
    have e1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul kappa_le_theta (by linarith) (by positivity) (by positivity)
    have e2 : (κ : ℝ) * (m + 1) * Real.log (3 * h_max_ord) ≤ Θ * (Θ + 1) * (Θ ^ 2 + 2) :=
      mul_le_mul e1 h_witness_37 h_last_bound_3 (by positivity)
    have f1 : Θ * (Θ + 1) ≤ 2 * Θ ^ 2 := by nlinarith
    have f2 : Θ ^ 2 + 2 ≤ 2 * Θ ^ 2 := by nlinarith
    have eval_rename_sum_inr_eq_aeval_map : Θ * (Θ + 1) * (Θ ^ 2 + 2) ≤ (2 * Θ ^ 2) * (2 * Θ ^ 2) := mul_le_mul f1 f2 (by positivity) (by positivity)
    have bounded_rational_projection_from_linear_map : (2 * Θ ^ 2) * (2 * Θ ^ 2) = σ ^ 2 := by rw [sigma_def]; ring
    linarith
  have he0 : 0 < zmod_equidistribution_main.sieve_decay_power sc' 2 := by unfold zmod_equidistribution_main.sieve_decay_power; positivity
  have he1 : zmod_equidistribution_main.sieve_decay_power sc' 2 ≤ 1 := by
    unfold zmod_equidistribution_main.sieve_decay_power
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have h_log_le_sub_one : Real.log (zmod_equidistribution_main.sieve_decay_power sc' 2) = -((1 / 3 : ℝ) ^ 2) * Real.log sc'.T := by
    unfold zmod_equidistribution_main.sieve_decay_power; rw [Real.log_rpow valuation_subring_integral]
  set δ : ℝ := zmod_equidistribution_main.sieve_decay_power sc' 2 / (4 * m) with h_det_eq_6
  have hδ : 0 < δ := by positivity
  have hδ₁ : δ ≤ 1 := by
    rw [h_det_eq_6, div_le_one (by positivity)]; nlinarith
  have h := covering_bound_from_injective_finset (w := w) hinj h1 hR' v (mk_renaming_perm v) hσ h_sigma_8 hδ hδ₁
  have h_aeval_eq_submodule : ((mk_renaming_perm v : ℝ≥0) : ℝ) ≤ 4 := by cases v <;> norm_num [mk_renaming_perm]
  have h_nonneg_cast_2 : (0 : ℝ) ≤ ((mk_renaming_perm v : ℝ≥0) : ℝ) := (mk_renaming_perm v).2
  have hL : Real.log (σ / δ) = Real.log σ + Real.log (4 * m) + (1 / 9) * Real.log sc'.T := by
    have : σ / δ = σ * (4 * m) / zmod_equidistribution_main.sieve_decay_power sc' 2 := by rw [h_det_eq_6]; field_simp
    rw [this, Real.log_div (by positivity) he0.ne', Real.log_mul (by positivity) (by positivity), h_log_le_sub_one]
    ring
  have h_main_agr_result : Real.log σ ≤ σ - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have log_4_le_3 : Real.log (4 * m) ≤ 4 * m - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h_log_nonneg_13 : 0 ≤ Real.log σ := Real.log_nonneg hσ
  have h_log_nonneg_41 : 0 ≤ Real.log (4 * (m : ℝ)) := Real.log_nonneg (by linarith)
  have h_lt_ne_zero : 0 ≤ Real.log sc'.T := Real.log_nonneg (by linarith)
  have h_poly_coeff_nonneg : 0 ≤ 1 + Real.log (σ / δ) := by rw [hL]; positivity
  have hA : 1 + Real.log (σ / δ) ≤ 3 * Θ ^ 2 := by
    rw [hL]; rw [sigma_def] at h_main_agr_result; nlinarith
  have hrange : ((mk_renaming_perm v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤ (R : ℝ) / ϖ := by
    have ceiling_quotient_formula : 20 * σ * (1 + Real.log (σ / δ)) ≤ 20 * σ * (3 * Θ ^ 2) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    have degree_formula_local_embedding_approximation : (m : ℝ) * (20 * σ * (1 + Real.log (σ / δ))) ≤ Θ * (20 * σ * (3 * Θ ^ 2)) :=
      mul_le_mul h_m_le_theta ceiling_quotient_formula (by positivity) (by positivity)
    have unit_shift_lemma : ((mk_renaming_perm v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤ 4 * (Θ * (20 * σ * (3 * Θ ^ 2))) :=
      mul_le_mul h_aeval_eq_submodule degree_formula_local_embedding_approximation (by positivity) (by norm_num)
    have pair_four_eq_neg_2 : 4 * (Θ * (20 * σ * (3 * Θ ^ 2))) = 480 * Θ ^ 5 := by rw [sigma_def]; ring
    have pair_five_eq_inv : 480 * Θ ^ 5 ≤ Θ ^ 8 := by
      have : (480 : ℝ) ≤ Θ ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) hΘ 3]
      have h5 : (0 : ℝ) ≤ Θ ^ 5 := by positivity
      calc 480 * Θ ^ 5 ≤ Θ ^ 3 * Θ ^ 5 := mul_le_mul_of_nonneg_right this h5
        _ = Θ ^ 8 := by ring
    have bounded_isotropic_set_cardinality : Θ ^ 8 ≤ (R : ℝ) / ϖ := by rw [le_div_iff₀ hϖ]; linarith
    linarith
  have h_sum_bound_3 : ((mk_renaming_perm v : ℝ≥0) : ℝ) * (m * δ) ≤ zmod_equidistribution_main.sieve_decay_power sc' 2 := by
    have : (m : ℝ) * δ = zmod_equidistribution_main.sieve_decay_power sc' 2 / 4 := by rw [h_det_eq_6]; field_simp
    rw [this]; nlinarith
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, step_function_threshold_probabilistic_independence_bounds.mono hu hrange, hd.trans h_sum_bound_3⟩

end spectral_character_approximation.morphism_structure
